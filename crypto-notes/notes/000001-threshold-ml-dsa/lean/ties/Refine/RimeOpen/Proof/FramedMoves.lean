import Refine.RimeOpen.Statement.Framed
import Refine.RimeOpen.Proof.GameTop
import Refine.RimeOpen.Proof.Face.Signer
/-! # Each call of the game with heads gives the reply of the game without them, under its head -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Frames
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open rime.open_link (OpenSigner)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

/-- The process, the step and the request of a call of a session. -/
def stepOf : Call φ κ × Slice U8 → Option (ℕ × host.Step × Slice U8)
  | (.offer m, q) => some (m, .Offer, q) | (.commit m b, _) => some (m, .Commit, b) | (.reveal m b .., _) => some (m, .Reveal, b)
  | (.sign m b, _) => some (m, .Sign, b) | (.pair m b .., _) => some (m, .Pair, b) | _ => none
/-- The call reaches a step: an Offer request has 32 bytes, and a request that is read leaves room. -/
def Passes : Call φ κ × Slice U8 → Prop
  | (.offer _, q) => q.length = 32 | (.reveal _ b .., _) | (.pair _ b .., _) => Room b.length | _ => True
def tag (O : Oracles φ κ) (s : State φ κ) (y : Call φ κ × Slice U8) (r : Option Bytes) : Option Bytes := match stepOf y with
  | none => r
  | some (m, step, q) => match r, s.processes[m]? with
    | some v, some z => some (Host.head O z.2.2.gid (z.2.1.val + 1) step (bytes q.val) ++ v) | _, _ => none
theorem of_bind {α β : Type} {x : Result α} {k : α → Result β} {z} (h : x >>= k = ok z) : ∃ a, x = ok a ∧ k a = ok z := by
  cases x using Result.cases with
  | _ => first
    | exact ⟨_, rfl, (bind_tc_ok ..).symm.trans h⟩
    | (have := congrArg Result.match h; simp only [bind_tc_vis, bind_tc_div, Result.match.ok, Result.match.vis, Result.match.div] at this; cases this)
theorem not_fail {α : Type} {e} {z : α} : (fail e : Result α) ≠ ok z := fun h => by
  have := congrArg Result.match h
  rw [Result.fail_eq_vis, Result.match.vis, Result.match.ok] at this; cases this
/-- Each value of the call meets P. -/
@[irreducible] def Ends {α : Type} (P : α → Prop) (x : Result α) : Prop := ∀ z, x = ok z → P z
section
variable {α β : Type} {P : β → Prop}
theorem Ends.at {x z} (h : Ends P x) (e : x = ok z) : P z := by unfold Ends at h; exact h z e
theorem ends_ok {z} (h : P z) : Ends P (ok z) := by unfold Ends; exact fun _ e => Result.ok_injective e ▸ h
theorem ends_fail {e} : Ends P (fail e) := by unfold Ends; exact fun _ e => (not_fail e).elim
theorem ends_bind {x : Result α} {k} (h : ∀ a, Ends P (k a)) : Ends P (x >>= k) := by
  unfold Ends; exact fun _ e => let ⟨a, _, e⟩ := of_bind e; (h a).at e
theorem ends_elim {o : Option α} {a f} (h : Ends P a) (h' : ∀ x, Ends P (f x)) : Ends P (o.elim a f) := by cases o; exacts [h, h' _]
end
theorem head_length (O : Oracles φ κ) (gid l step q) : (Host.head O gid l step q).length = 64 := length_B _
theorem drop_head {w z : List U8} {a : Bytes} (l : a.length = 64) (h : bytes w = a ++ bytes z) : w.drop 64 = z :=
  Rust.bytes_injective (by rw [bytes_drop, h, List.drop_left' l])
theorem last_same {w z : List U8} {a : Bytes} (l : a.length = 64) (h : bytes w = a ++ bytes z) (n : 64 ≤ z.length) :
    w.drop (w.length - 64) = z.drop (z.length - 64) := by
  have := congrArg List.length h
  rw [Rust.bytes_length, List.length_append, l, Rust.bytes_length] at this
  rw [← drop_head l h, List.drop_drop, List.length_drop, show 64 + (w.length - 64 - 64) = w.length - 64 by omega]

variable [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8} {L : Description (G φ κ) → KeyLinks φ κ × Links φ κ}
  {vk : Outer.Keys ℓ (φ.world κ)} {s s' : State φ κ} {f : Front φ κ} {m : Outer.State ℓ (φ.world κ)} {r : Option Bytes} {c₁ : Key} {c₂ : Seed}
/-- A call that is held back changes nothing. -/
theorem held_back (F : ∀ (n : ℕ) x i g, s.processes[n]? = some (x, i, g) → ∃ S a, SignerFace O g S ⟨x⟩ a) {y} (hy : ¬ Passes y) :
    serveFramed O c₁ c₂ y s = ok (none, s) := by
  obtain ⟨y, q⟩ := y
  cases y <;> try exact (hy trivial).elim
  case offer n =>
    cases e : s.processes[n]? with
    | none => simp only [serveFramed, e, Option.elim_none]
    | some z =>
      obtain ⟨x, i, g⟩ := z
      obtain ⟨S, a, F⟩ := F n x i g e
      obtain ⟨r₁, e₁, h₁⟩ := spec_imp_exists (F.offer q (arr 48#usize c₂))
      rw [if_pos (show q.length ≠ 32 from hy)] at h₁
      obtain ⟨_, rfl, -⟩ := h₁
      simp only [serveFramed, e, Option.elim_some, e₁, bind_tc_ok]
  all_goals exact if_pos hy
/-- Only Name and Recover change the description or the processes. -/
theorem serve_same {y} (h1 : ∀ p, y ≠ .name p) (h2 : ∀ i b, y ≠ .recover i b) (e : serve O c₁ c₂ y s = ok (r, s')) :
    s'.processes = s.processes ∧ s'.description = s.description ∧ s'.vk = s.vk := by
  cases y <;> try first | exact (h1 _ rfl).elim | exact (h2 _ _ rfl).elim
  all_goals
    refine Ends.at (P := fun z : _ × State φ κ => z.2.processes = s.processes ∧ z.2.description = s.description ∧ z.2.vk = s.vk) ?_ e
    simp only [serve]
    repeat' first
      | with_reducible apply ends_bind | with_reducible apply ends_elim | with_reducible exact ends_fail
      | (with_reducible apply ends_ok; first | exact ⟨rfl, rfl, rfl⟩ | (dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩))
      | split | intro _
theorem serve_recover {i b} (e : serve O c₁ c₂ (.recover i b) s = ok (r, s')) : s'.description = s.description ∧ s'.vk = s.vk ∧
    (r = none ∧ s'.processes = s.processes ∨ r = some [] ∧ ∃ p y x g, s.description = some p ∧ decode (IsRecord p (bytes b.val)) = some y ∧
      run O () (check p y) = some g ∧ s'.processes = s.processes ++ [(x, i, g)]) := by
  cases hp : s.description with
  | none => simp only [serve, hp, Option.elim_none] at e; cases Result.ok_injective e; exact ⟨hp, rfl, .inl ⟨rfl, rfl⟩⟩
  | some p =>
    simp only [serve, hp, Option.elim_some] at e
    split at e
    · cases Result.ok_injective e; exact ⟨hp, rfl, .inl ⟨rfl, rfl⟩⟩
    split at e
    · cases Result.ok_injective e; exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨d, -, e⟩ := of_bind e
    obtain ⟨x | a, -, e⟩ := of_bind e
    swap; · cases Result.ok_injective e; exact ⟨hp, rfl, .inl ⟨rfl, rfl⟩⟩
    cases hy : decode (IsRecord p (bytes b.val)) with
    | none => simp only [hy, Option.bind_none, Option.elim_none] at e; exact (not_fail e).elim
    | some y =>
      cases hg : run O () (check p y) with
      | none => simp only [hy, Option.bind_some, hg, Option.elim_none] at e; exact (not_fail e).elim
      | some g =>
        simp only [hy, Option.bind_some, hg, Option.elim_some] at e
        cases Result.ok_injective e
        exact ⟨rfl, rfl, .inr ⟨rfl, p, y, x, g, rfl, hy, hg, rfl⟩⟩

variable (hℓ : ℓ ∈ lines) (hX : Computes φ O) (M : Meets O D L) (h : Sim O L vk s f m)
include hℓ hX M h
theorem process (n : ℕ) : s.processes[n]? = none ∨ ∃ x g a p, s.processes[n]? = some (x, a.i, g) ∧
    m.processes[n]? = some (g, a) ∧ m.description = some p ∧ Signs O (L p).2 x g a ∧ SignerFace O g (L p).2 ⟨x⟩ a := by
  obtain e | ⟨⟨x, i, g⟩, ⟨g', a⟩, j, e1, e2, e3, c1, c2, c3, p, hp, hx⟩ := h.processes.cases n
  · exact .inl e.1
  dsimp only at c1 c2 c3 hx; subst c1 c2 c3
  obtain ⟨-, K, S⟩ := M p (h.names p hp).1
  obtain ⟨h1, h2⟩ := K.holds _ _ _ hx
  exact .inr ⟨x, _, a, p, e1, e2, hp, S x _ a hx,
    Face.signerFace hℓ hX (at_ok (K.shows _ _ (at_ok h1 rfl)).2.1 rfl) (at_ok h2 rfl) (S x _ a hx)⟩
theorem faces (n : ℕ) (x i g) (e : s.processes[n]? = some (x, i, g)) : ∃ S a, SignerFace O g S ⟨x⟩ a := by
  obtain e' | ⟨x', g', a, p, e', -, -, -, F⟩ := process hℓ hX M h n <;> rw [e] at e' <;> cases e'
  exact ⟨_, _, F⟩
theorem framed_offer {n q} (hq : q.length = 32) (e : serve O c₁ c₂ (.offer n) s = ok (r, s')) :
    serveFramed O c₁ c₂ (.offer n, q) s = ok (tag O s (.offer n, q) r, s') := by
  obtain e1 | ⟨x, g, a, p, e1, e2, hp, S, F⟩ := process hℓ hX M h n
  · simp only [serve, e1, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, e1, Option.elim_none, tag, stepOf]
  obtain ⟨r₁, e₁, h₁⟩ := spec_imp_exists (F.offer q (arr 48#usize c₂))
  rw [if_neg (not_not.2 hq)] at h₁
  obtain ⟨r₀, e₀, h₀⟩ := h₁
  simp only [serve, e1, Option.elim_some, e₀, bind_tc_ok] at e
  simp only [serveFramed, e1, Option.elim_some, e₁, bind_tc_ok, tag, stepOf]
  rcases r₀ with ⟨o, v⟩ | err
  · obtain ⟨⟨o', w⟩, rfl, rfl, h2⟩ := h₀
    cases Result.ok_injective e
    dsimp only at h2 ⊢
    rw [drop_head (head_length ..) h2, h2]; rfl
  · cases h₀; cases Result.ok_injective e; rfl
theorem framed_commit {n b q} (e : serve O c₁ c₂ (.commit n b) s = ok (r, s')) :
    serveFramed O c₁ c₂ (.commit n b, q) s = ok (tag O s (.commit n b, q) r, s') := by
  obtain e1 | ⟨x, g, a, p, e1, e2, hp, S, F⟩ := process hℓ hX M h n
  · simp only [serve, e1, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, e1, Option.elim_none, tag, stepOf]
  cases c : (s.kept n).offered (handle b) with
  | none =>
    simp only [serve, e1, Option.elim_some, c, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, e1, Option.elim_some, c, Option.elim_none, tag, stepOf]
  | some o =>
    obtain ⟨fr, -, ho⟩ := (h.kept n).1.some c
    replace ho := ho.get hp e2
    obtain ⟨r₁, e₁, r₀, e₀, h₀⟩ := spec_imp_exists (F.commit o b (arr 48#usize c₂) (.inl ⟨_, ho⟩))
    simp only [serve, e1, Option.elim_some, c, e₀, bind_tc_ok] at e
    simp only [serveFramed, e1, Option.elim_some, c, e₁, bind_tc_ok, tag, stepOf]
    rcases r₀ with ⟨k, o', v⟩ | err
    swap; · cases h₀; cases Result.ok_injective e; rfl
    obtain ⟨⟨k', o'', w⟩, rfl, rfl, rfl, h2⟩ := h₀
    dsimp only at h2
    cases hd : decode (ReadsCommit (φ := φ) (κ := κ) (handle b) a.i (bytes b.val)) with
    | none => rw [hd] at e; exact (not_fail e).elim
    | some y =>
      rw [hd] at e; cases Result.ok_injective e
      have p := (at_ok (S.commit o _ b _ ho) e₀).2 _ _ _ (decode_some hd).1
      rw [if_neg (not_not.2 (decode_some hd).2), if_neg (not_not.2 rfl)] at p
      obtain ⟨rep, -, p, -⟩ := matches_ok p
      have l : 64 ≤ v.val.length := by rw [Sess.of_bytes p, commitBytes, List.length_append, length_B]; omega
      dsimp only
      rw [show w.length = w.val.length from rfl, last_same (head_length ..) h2 l, h2]; rfl
theorem framed_sign {n b q} (e : serve O c₁ c₂ (.sign n b) s = ok (r, s')) :
    serveFramed O c₁ c₂ (.sign n b, q) s = ok (tag O s (.sign n b, q) r, s') := by
  obtain e1 | ⟨x, g, a, p, e1, e2, hp, S, F⟩ := process hℓ hX M h n
  · simp only [serve, e1, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, e1, Option.elim_none, tag, stepOf]
  cases c : (s.kept n).revealed (handle b) with
  | none =>
    simp only [serve, e1, Option.elim_some, c, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, e1, Option.elim_some, c, Option.elim_none, tag, stepOf]
  | some z =>
    obtain ⟨z, T, cn⟩ := z
    obtain ⟨y, -, -, -, -, -, hz⟩ := (h.kept n).3.some c
    obtain ⟨r₁, e₁, r₀, e₀, h₀⟩ := spec_imp_exists (F.sign z b (.inl ⟨_, _, (hz.get hp e2).2⟩))
    simp only [serve, e1, Option.elim_some, c, e₀, bind_tc_ok] at e
    simp only [serveFramed, e1, Option.elim_some, c, e₁, bind_tc_ok, tag, stepOf]
    rcases r₀ with v | err
    swap; · cases h₀; cases Result.ok_injective e; rfl
    obtain ⟨w, rfl, h2⟩ := h₀
    cases hd : decode (ReadsSign (handle b) T a.i (bytes b.val)) with
    | none => rw [hd] at e; exact (not_fail e).elim
    | some y => rw [hd] at e; cases Result.ok_injective e; dsimp only; rw [h2]; rfl
omit hℓ hX M h X in
theorem asked {α : Type} {g a k b} {z : α} {P : α → Req ℓ (φ.world κ) → Prop} (h : OnAsk O g a k b (.Ok z) P) :
    ∃ u pick cms padded ctx M, P z (.reveal u pick cms padded ctx M) := by
  obtain ⟨y, hy⟩ : ∃ y, IsAsk k.S b y := by by_contra n; push_neg at n; exact not_refuses (h.1 n)
  cases y <;> try exact hy.elim
  have p := h.2 _ _ _ _ _ _ hy
  split_ifs at p <;> try exact (not_refuses p).elim
  have := gives_ok p
  exact ⟨_, _, _, _, _, _, this⟩
theorem framed_reveal {n b u c e' q} (hb : Room b.length) (e : serve O c₁ c₂ (.reveal n b u c e') s = ok (r, s')) :
    serveFramed O c₁ c₂ (.reveal n b u c e', q) s = ok (tag O s (.reveal n b u c e', q) r, s') := by
  obtain e1 | ⟨x, g, a, p, e1, e2, hp, S, F⟩ := process hℓ hX M h n
  · simp only [serve, e1, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, if_neg (not_not.2 hb), e1, Option.elim_none, tag, stepOf]
  cases c0 : (s.kept n).committed (handle b) with
  | none =>
    simp only [serve, e1, Option.elim_some, c0, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, if_neg (not_not.2 hb), e1, Option.elim_some, c0, Option.elim_none, tag, stepOf]
  | some z =>
    obtain ⟨w, T⟩ := z
    obtain ⟨k, -, -, -, -, hw⟩ := (h.kept n).2.some c0
    replace hw := (hw.get hp e2).2
    obtain ⟨r₁, e₁, r₀, e₀, h₀⟩ := spec_imp_exists (F.read w b (.inl ⟨_, hw⟩) hb).1
    simp only [serve, e1, Option.elim_some, c0, e₀, bind_tc_ok] at e
    simp only [serveFramed, if_neg (not_not.2 hb), e1, Option.elim_some, c0, e₁, bind_tc_ok, tag, stepOf]
    rcases r₀ with z | err
    swap; · cases h₀; cases Result.ok_injective e; rfl
    obtain ⟨y, rfl, rfl, h2⟩ := h₀
    cases hd : decode (ReadsAsk (handle b) T (bytes b.val)) with
    | none => rw [hd] at e; exact (not_fail e).elim
    | some t =>
      rw [hd] at e
      have p := asked (at_ok (S.read w k b hw) e₀)
      obtain ⟨r₃, e₃, r₂, e₂, h₂⟩ := spec_imp_exists (F.reveal y (arr 64#usize g.gid) u c e' (.inl ⟨k, p⟩)).1
      simp only [e₂, bind_tc_ok] at e
      simp only [e₃, bind_tc_ok]
      rcases r₂ with ⟨nx, v⟩ | err
      swap; · cases h₂; cases Result.ok_injective e; rfl
      obtain ⟨⟨nx', out⟩, rfl, rfl, h3⟩ := h₂
      dsimp only at e h3 ⊢
      split at e
      · exact (not_fail e).elim
      · rename_i ok'
        cases Result.ok_injective e
        rw [if_neg ok', h3, bytes_append, h2]; rfl
theorem framed_pair {n b u c e' q} (hb : Room b.length) (e : serve O c₁ c₂ (.pair n b u c e') s = ok (r, s')) :
    serveFramed O c₁ c₂ (.pair n b u c e', q) s = ok (tag O s (.pair n b u c e', q) r, s') := by
  obtain e1 | ⟨x, g, a, p, e1, e2, hp, S, F⟩ := process hℓ hX M h n
  · simp only [serve, e1, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, if_neg (not_not.2 hb), e1, Option.elim_none, tag, stepOf]
  cases c0 : (s.kept n).committed (handle b) with
  | none =>
    simp only [serve, e1, Option.elim_some, c0, Option.elim_none] at e; cases Result.ok_injective e
    simp only [serveFramed, if_neg (not_not.2 hb), e1, Option.elim_some, c0, Option.elim_none, tag, stepOf]
  | some z =>
    obtain ⟨w, T⟩ := z
    obtain ⟨k, -, -, -, -, hw⟩ := (h.kept n).2.some c0
    replace hw := (hw.get hp e2).2
    obtain ⟨r₁, e₁, r₀, e₀, h₀⟩ := spec_imp_exists (F.read w b (.inl ⟨_, hw⟩) hb).2
    simp only [serve, e1, Option.elim_some, c0, e₀, bind_tc_ok] at e
    simp only [serveFramed, if_neg (not_not.2 hb), e1, Option.elim_some, c0, e₁, bind_tc_ok, tag, stepOf]
    rcases r₀ with ⟨z, other⟩ | err
    swap; · cases h₀; cases Result.ok_injective e; rfl
    obtain ⟨⟨y, other'⟩, rfl, rfl, rfl, h2⟩ := h₀
    dsimp only at h2
    cases hd : decode (ReadsAsk (handle b) T ((bytes b.val).take (b.length - 4675))) with
    | none => rw [hd] at e; exact (not_fail e).elim
    | some t =>
      rw [hd] at e
      have p := at_ok (S.readPair w k b hw) e₀
      split at p
      · exact (not_refuses p).elim
      obtain ⟨a1, a2, a3, a4, a5, a6, p, -⟩ := asked p
      obtain ⟨r₃, e₃, r₂, e₂, h₂⟩ := spec_imp_exists ((F.reveal y (arr 64#usize g.gid) u c e' (.inl ⟨k, _, _, _, _, _, _, p⟩)).2 other')
      obtain ⟨inner, e₄, e⟩ := of_bind e
      simp only [e₂, bind_tc_ok] at e
      simp only [e₄, e₃, bind_tc_ok]
      rcases r₂ with v | err
      swap; · cases h₂; simp only [Bool.false_eq_true, false_and, if_false] at e ⊢; cases Result.ok_injective e; rfl
      obtain ⟨out, rfl, h3⟩ := h₂
      dsimp only at e ⊢
      split at e
      · exact (not_fail e).elim
      · rename_i ok'
        cases Result.ok_injective e
        rw [if_neg ok', h3, bytes_append, h2]; rfl
theorem framed_recover {i b q} : serveFramed O c₁ c₂ (.recover i b, q) s = serve O c₁ c₂ (.recover i b) s := by
  cases hp : m.description with
  | none => simp only [serve, serveFramed, h.desc, hp, Option.elim_none]
  | some p =>
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    simp only [serve, serveFramed, elim_eq (h.desc.trans hp)]
    refine ite_congr rfl (fun _ => rfl) fun hi => ite_congr rfl (fun _ => rfl) fun _ => ?_
    obtain ⟨r, e, h0, h1, h2⟩ := spec_imp_exists (K.recover (arr 32#usize (s.seed i)) b)
    obtain ⟨r', e', hr⟩ := spec_imp_exists (Host.expects.2.2.2.2.1 _ _ _ _ e)
    simp only [d, bind_tc_ok, e, e']
    rcases r with x | a
    swap; · cases hr; rfl
    have form : params.Row.form x.g.row = ok .Open := by
      by_cases c : headBytes p <+: bytes b.val
      swap; · exact (not_refuses (h0 c)).elim
      by_cases c' : ∃ y, IsRecord p (bytes b.val) y
      swap; · exact (not_refuses (h1 c fun y a => c' ⟨y, a⟩)).elim
      obtain ⟨y, hy⟩ := c'
      obtain ⟨z, -, hz, -⟩ := matches_ok ((h2 y hy).2 i (h.lists hp hi))
      obtain ⟨-, -, -, hf, -⟩ := at_ok (K.sizes _ _ (at_ok (K.holds _ _ _ hz).1 rfl)) rfl
      obtain ⟨f, ef, rfl⟩ := spec_imp_exists hf
      exact ef
    dsimp only at hr
    rw [if_pos form] at hr
    cases hr; rfl
theorem framed_call {y} (hy : Passes y) (e : serve O c₁ c₂ y.1 s = ok (r, s')) : serveFramed O c₁ c₂ y s = ok (tag O s y r, s') := by
  obtain ⟨y, q⟩ := y
  cases y
  case recover => exact (framed_recover hℓ hX M h).trans e
  case offer => exact framed_offer hℓ hX M h hy e
  case commit => exact framed_commit hℓ hX M h e
  case reveal => exact framed_reveal hℓ hX M h hy e
  case sign => exact framed_sign hℓ hX M h e
  case pair => exact framed_pair hℓ hX M h hy e
  all_goals exact e
end Rime.Tie.OpenTie.Code.Frames
