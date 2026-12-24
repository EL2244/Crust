import RimeCapped.Levers.Proof.Any.End.HostsDue
import RimeCapped.Proof.End.Swap
/-! # Any T of N: the simulator makes at most 2 G + 2^19 calls of H of its own for each attempt -/
noncomputable section
namespace RimeCapped.Levers.Any.Count
open Classical Finset Function Common
open RimeCapped.Count (passOn beside_eq mem_map mem_pure spends_mono spends_bind calls_map calls_after)
variable {G : Sharing} {α β : Type} {early : Bool} {S : Source G} {A : Mat}

variable (early S A) in
/-- With n calls left, the player ends with a value, a state of the box and a number of calls left that meet P. -/
def Pays (p : Box.Player G α) (b : Box.State S) (n : ℕ) (P : α → Box.State S → ℕ → Prop) : Prop :=
  Law.Spends (fun _ => true) (p.serve (passOn (Box.answer early S A)) b) n fun r left => P r.1 r.2 left
theorem Pays.mono {p : Box.Player G α} {b n n'} {P P' : α → Box.State S → ℕ → Prop} (h : Pays early S A p b n P) (l : n ≤ n')
    (i : ∀ a b m m', m ≤ m' → P a b m → P' a b m') : Pays early S A p b n' P' :=
  spends_mono h l fun r => i r.1 r.2
theorem pays_hash {y : Bytes} {f : Out → Box.Player G α} {b n P} (h : ∀ o, Pays early S A (f o) b n P) :
    Pays early S A (Sim.hash y >>= f) b (n + 1) P := ⟨Nat.le_add_left _ _, h⟩
theorem pays_box {c : Box.Call G} {f : c.Reply → Box.Player G α} {b n P}
    (h : ∀ r ∈ (Box.answer early S A c b).support, Pays early S A (f r.1) r.2 n P) : Pays early S A (Sim.box c >>= f) b n P := h
theorem pays_elim (o : Option β) {x : Box.Player G α} {f : β → Box.Player G α} {b n P} (hx : Pays early S A x b n P)
    (hf : ∀ a, Pays early S A (f a) b n P) : Pays early S A (o.elim x f) b n P := by
  cases o
  exacts [hx, hf _]
theorem pays_of_calls {p : Box.Player G α} {k m : ℕ} {X : α → Prop} (h : p.Calls Sum.isLeft k) (hX : Leaves X p) (b : Box.State S) :
    Pays early S A p b (k + m) fun a b' left => X a ∧ (∀ i, att b i ≤ att b' i) ∧ m ≤ left := by
  induction p generalizing k b with
  | ret a => exact ⟨hX, fun _ => le_rfl, Nat.le_add_left _ _⟩
  | draw q f ih => exact fun x _ => ih x (h x) (hX x) b
  | ask x f ih =>
    cases x with
    | inl y =>
      have h1 : 1 ≤ k := h.1
      exact (pays_hash (y := y) fun o => ih o (h.2 o) (hX o) b).mono (by simp only [Sum.isLeft_inl, Bool.toNat_true]; omega)
        fun _ _ _ _ l e => ⟨e.1, e.2.1, e.2.2.trans l⟩
    | inr c =>
      exact pays_box (c := c) fun r hr => (ih r.1 (h.2 r.1) (hX r.1) r.2).mono le_rfl
        fun _ _ _ _ l e => ⟨e.1, fun i => (att_le c b hr i).trans (e.2.1 i), e.2.2.trans l⟩
theorem read_calls (s : Sim.State G) (y : Bytes) : (Sim.read s y).Calls Sum.isLeft 1 := by
  unfold Sim.read
  cases s.written y
  exacts [.call_one _, .pure _ _]
theorem box_calls (c : Box.Call G) : (Sim.box c).Calls Sum.isLeft 0 := .call_zero rfl 0
theorem calls_elim {Q : Type} {R : Q → Type} {o : Q → Bool} {k : ℕ} (v : Option β) {x : Prog Q R α} {f : β → Prog Q R α}
    (hx : x.Calls o k) (hf : ∀ a, (f a).Calls o k) : (v.elim x f).Calls o k := by
  cases v
  exacts [hx, hf _]

theorem hash_calls (y : Bytes) : (Sim.hash (G := G) y).Calls Sum.isLeft 1 := .call_one _
theorem seek_calls (n : ℕ) : (firstSome (Sim.seek G) n).Calls Sum.isLeft (n * (1 + 0)) :=
  Prog.Calls.firstSome (.sample_bind fun _ => (hash_calls _).bind fun _ => .pure _ _) n
theorem challenges_calls (mu) (I : G.ρ.Places) (a) : (Row.challenges (Sim.hash (G := G)) mu I a).Calls Sum.isLeft (G.ρ.G * (2 * 1)) :=
  Prog.Calls.each fun _ => (Prog.Calls.challengeOf hash_calls _ _).map
theorem pays_then {p : Box.Player G α} {f : α → Box.Player G β} {b : Box.State S} {n P} {P' : β → Box.State S → ℕ → Prop}
    (hP : ∀ a b n n', n ≤ n' → P' a b n → P' a b n') (h : Pays early S A p b n P)
    (hf : ∀ a b' m, P a b' m → Pays early S A (f a) b' m P') : Pays early S A (p >>= f) b n P' := by
  unfold Pays; rw [serve_seq]
  exact spends_bind (spends_mono h le_rfl fun r m m' l e => (hf r.1 r.2 m e).mono l hP)

/-- The calls that are due are left, and m more. -/
def Left (m : ℕ) (r : β × Sim.State G) (b : Box.State S) (left : ℕ) : Prop := Named r.2 ∧ due r.2 (att b) + m ≤ left
theorem Left.mono {m : ℕ} (r : β × Sim.State G) (b : Box.State S) (n n' : ℕ) (l : n ≤ n') (h : Left m r b n) : Left m r b n' :=
  ⟨h.1, h.2.trans l⟩
variable {s : Sim.State G} {b : Box.State S} {m : ℕ}
theorem pays_calm {p : Box.Player G (β × Sim.State G)} {k : ℕ} (hs : Named s) (h : p.Calls Sum.isLeft k)
    (hX : Leaves (fun r => Calm s r.2) p) : Pays early S A p b (k + (due s (att b) + m)) (Left m) :=
  (pays_of_calls h hX b).mono le_rfl fun _ _ _ _ l e => ⟨e.1.2.2 hs, by have := e.1.due e.2.1; omega⟩

theorem member_some {n : Name G} {g u y} (e : s.log.member n g = some (u, y)) : s.log.attempts n = some u := by
  simp only [Core.Record.member, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, h, _, -, _, -, _, -, rfl, -⟩ := e
  exact (Option.filter_eq_some_iff.1 h).1

variable (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (hs : Named s)
include hs
theorem pays_draw (i ℓ join) : Pays early S A (Sim.answer shown img (.draw i ℓ join) s) b (due s (att b) + m) (Left m) := by
  rw [Sim.answer]
  refine pays_elim _ ⟨hs, le_rfl⟩ fun key => pays_box fun r hr => ?_
  rw [mem_pure hr]
  dsimp only
  split
  · exact ⟨hs, le_rfl⟩
  rename_i h
  obtain ⟨h0, h⟩ := not_or.1 h
  obtain ⟨⟨h1, -⟩, h2⟩ := not_not.1 h
  have fresh : 2 * G.ρ.G + 2 ^ 19 ≤ weight s (att b) (i, att b i) := by rw [weight, if_pos ⟨h0, le_rfl⟩]; omega
  have last (keys : G.ρ.Keys) (τ : Sim.Toss G) (arm) (b' : Box.State S) (l' : ∀ j, att b j ≤ att b' j) (n k : ℕ) (hk : k ≤ if i ∈ G.C.1 then 0 else 2 ^ 19)
      (hn : due s (att b) + m ≤ n + k) :
      Pays early S A (Sim.box (.draw i ℓ arm) >>= fun k => pure (k.join.elim (some (0, keys), { s with lost := true }) fun k =>
        (some (Row.low k, keys), { s with log := s.log.drawn (i, (b.books i).att) ℓ join (Row.low k) keys k τ }))) b' n (Left m) := by
    refine pays_box fun r hr => ?_
    obtain ⟨l, up⟩ := draw_att hr
    have l (j) := (l' j).trans (l j)
    have fin {s' : Sim.State G} (lost : s.lost → s'.lost) (w : ∀ x ≠ (i, att b i), Waits s' x → Waits s x)
        (gone : ¬ (¬ s'.lost ∧ att r.2 i ≤ att b i)) : due s' (att r.2) + m ≤ n := by
      have other (x) (hx : x ≠ (i, att b i)) := weight_le lost l (w x hx)
      split_ifs at hk with c
      · have := due_out other c; omega
      · have := due_lt (k := 2 ^ 19) other c h1 (le_trans (by rw [weight, if_neg gone]; split_ifs <;> omega) fresh); omega
    show Left m _ _ _
    rcases e : r.1.join with _ | k
    · exact ⟨hs, fin (fun _ => rfl) (fun _ _ => id) fun c => c.1 rfl⟩
    · have up := up (by cases e' : r.1 <;> simp_all)
      have c := drawn_calm (s := s) (s' := { s with log := s.log.drawn (i, (b.books i).att) ℓ join (Row.low k) keys k τ }) h1 rfl
      exact ⟨c.2 hs, fin id c.1 fun d => ((l' i).trans_lt up).not_ge d.2⟩
  intro keys _
  rcases join with _ | x
  · exact last keys _ _ b (fun _ => le_rfl) _ 0 (Nat.zero_le _) le_rfl
  have hi : i ∉ G.C.1 := (mem_sdiff.1 (h2 x rfl).1).2
  have big : 2 ^ 19 ≤ due s (att b) := le_trans (le_trans le_add_self fresh)
    (single_le_sum (f := weight s (att b)) (fun _ _ => Nat.zero_le _) (mem_product.2 ⟨mem_compl.2 hi, mem_range.2 h1⟩))
  intro β _
  show Pays early S A (ite _ _ _ >>= _) b _ _
  split
  · have any : Leaves (fun _ => True) (firstSome (Sim.seek G) (2 ^ 19)) := by
      rw [← bind_pure (firstSome _ _)]; exact leaves_any _ fun _ => trivial
    have e : due s (att b) + m = 2 ^ 19 * (1 + 0) + (due s (att b) + m - 2 ^ 19) := by omega
    rw [e]
    exact pays_then Left.mono (pays_of_calls (seek_calls _) any b) fun o b' n e => last keys _ _ b' e.2.1 n (2 ^ 19) (by rw [if_neg hi]) (by have := e.2.2; omega)
  · exact last keys _ _ b (fun _ => le_rfl) _ 0 (Nat.zero_le _) le_rfl
theorem pays_reveal (n aim) : Pays early S A (Sim.answer shown img (.reveal n aim) s) b (due s (att b) + m) (Left m) := by
  have calm {r : Option (G.ρ.Index × Option G.ρ.Fine × Fin G.ρ.k) × Sim.State G} (c : Calm s r.2) :
      Pays early S A (pure r) b (due s (att b) + m) (Left m) := by
    simpa using pays_calm (early := early) (A := A) (m := m) (k := 0) (p := pure r) hs (.pure _ _) c
  rw [Sim.answer]
  rcases hu : Option.filter _ (s.log.attempts n) with _ | u
  · exact calm (r := (none, s)) (.refl s)
  obtain ⟨hu, hw⟩ := Option.filter_eq_some_iff.1 hu
  have hw := of_decide_eq_true hw
  rw [Option.elim_some]
  intro ν _
  show Pays early S A (u.kept.elim _ _) b _ _
  cases u.kept with
  | none => exact calm (calm_put hu rfl rfl id fun _ => hw)
  | some v =>
    rw [Option.elim_some]
    rcases e : s.log.aims n u aim with _ | ⟨j, t, x, e'⟩
    · exact calm (calm_put hu rfl rfl id fun _ => hw)
    have team : u.team.isSome := by
      rcases c : u.team with _ | y
      · simp [Core.Record.aims, c] at e
      · rfl
    simp only [Option.elim_some]
    split
    · exact calm (calm_put hu rfl rfl (fun _ => rfl) fun _ => hw)
    let X (r : Option (G.ρ.Index × Option G.ρ.Fine × Fin G.ρ.k) × Sim.State G) : Prop :=
      r.2.log.attempts = update s.log.attempts n (some { u with stage := .shown, kept := some v }) ∧ (s.lost → r.2.lost)
    have less {s' : Sim.State G} {a'} (l : ∀ i, att b i ≤ a' i) (c : s'.log.attempts = update s.log.attempts n (some { u with stage := .shown, kept := some v }))
        (lost : s.lost → s'.lost) : Named s' ∧ due s' a' + 2 * G.ρ.G ≤ due s (att b) := by
      have k := calm_put hu c rfl lost fun _ => hw
      refine ⟨k.2.2 hs, due_lt (fun y _ => weight_le lost l (k.2.1 y)) ((hs n u hu).2 team) (hs n u hu).1 ?_⟩
      rw [weight, weight, if_neg (show ¬ Waits s' n by simp [Waits, c]), if_pos (show Waits s n from ⟨u, hu, hw⟩), add_zero]
      refine add_le_add_left ?_ _
      split_ifs with x y <;> first | rfl | omega | exact absurd ⟨mt lost x.1, (l _).trans x.2⟩ y
    have := (less (s' := { s with log := s.log.put n { u with stage := .shown, kept := some v } }) (fun _ => le_rfl) rfl id).2
    refine (pays_of_calls (X := X) (k := G.ρ.G * (2 * 1) + 0) (m := due s (att b) + m - 2 * G.ρ.G)
      ((challenges_calls ..).bind fun _ => .sample_bind fun _ => ?_) (leaves_any _ fun _ => leaves_any _ fun _ => ?_) b).mono (by omega) fun r b' _ _ l e => ?_
    · split
      exacts [trivial, fun _ => trivial]
    · split
      exacts [⟨rfl, id⟩, fun _ => ⟨rfl, id⟩]
    · have := less e.2.1 e.1.1 e.1.2
      exact ⟨this.1, by have := e.2.2; omega⟩
theorem pays_answer (c : Core.Call G) :
    Pays early S A (Sim.answer shown img c s) b (c.isHash.toNat + (due s (att b) + m)) (Left m) := by
  have calm : Calm s s := .refl s
  cases c with
  | draw i ℓ join => exact (pays_draw shown img hs i ℓ join).mono (Nat.le_add_left _ _) Left.mono
  | reveal n aim => exact (pays_reveal shown img hs n aim).mono (Nat.le_add_left _ _) Left.mono
  | hash y => exact pays_calm hs (read_calls s y).map (leaves_map _ fun _ => calm)
  | books | slot | close => exact pays_calm hs (box_calls _).map (leaves_map _ fun _ => calm)
  | deal rest =>
    refine pays_calm hs (.pure _ _) ?_
    show Calm s (ite _ _ _ : _ × _).2
    split <;> exact calm
  | flag n =>
    refine pays_calm hs (.pure _ _) ?_
    show Calm s (Option.elim _ _ _ : _ × _).2
    rcases e : s.log.member n .shown with _ | ⟨u, t, ⟨I, y⟩, v⟩
    · exact calm
    · exact calm_put (member_some e) rfl rfl id fun c => by split_ifs at c <;> simp at c
  | refine n how =>
    rw [Sim.answer]
    rcases hu : Option.filter _ (s.log.attempts n) with _ | u
    · exact pays_calm hs (.pure _ _) calm
    obtain ⟨hu, hw⟩ := Option.filter_eq_some_iff.1 hu
    rw [Option.elim_some]
    refine pays_calm hs (calls_elim _ (.pure _ _) fun x => ?_) (leaves_elim _ calm fun x => leaves_any _ fun r => ?_)
    swap
    · exact show Calm s { s with log := s.log.put n { u with stage := if r.isSome then .kept else .dropped, kept := r } } from
        calm_put hu rfl rfl id fun _ => by simp [of_decide_eq_true hw]
    exact (calls_elim (k := 0) _ (.pure _ _) fun _ => (box_calls _).map).bind (b := 0) fun _ => trivial
  | respond n =>
    rw [Sim.answer]
    rcases e : s.log.member n .flagged with _ | ⟨u, t, y⟩
    · exact pays_calm hs (.pure _ _) calm
    refine pays_calm hs ((box_calls _).bind (b := 0) fun _ => trivial) (leaves_any _ fun z => ?_)
    show Calm s (ite _ _ _)
    split
    exacts [calm_put (member_some e) rfl rfl id fun c => by simp at c, calm]
omit hs
theorem pays_serve {B : Prog (Core.Call G) Core.Call.Reply α} {n : ℕ} (h : Law.Calls Core.Call.isHash B n) (hs : Named s) :
    Pays early S A (B.serve (Sim.answer shown img) s) b (n + (due s (att b) + m)) fun _ _ left => m ≤ left := by
  induction B generalizing n s b with
  | ret a => show m ≤ _; omega
  | draw q f ih => exact fun x hx => ih x (h x hx) hs
  | ask c f ih =>
    have h1 := h.1
    show Law.Spends _ ((Sim.answer shown img c s >>= _).serve _ b) _ _
    rw [serve_seq]
    refine spends_bind (spends_mono (pays_answer (m := n - c.isHash.toNat + m) shown img hs c) (by omega) fun r _ _ l l' => ?_)
    have := l'.2
    exact (ih r.1.1 (h.2 _) l'.1).mono (by omega) fun _ _ _ _ l e => e.trans l
/-- A run of the caller beside the simulator, and then a part with at most m calls of H. -/
theorem run_calls (h1 : 1 ≤ G.ρ.T) (h2 : G.ρ.T < G.N) {B : Core.Player G} {n : ℕ} (h : Law.Calls Core.Call.isHash B n)
    {f : Forgery × Sim.State G → Box.Player G α} (hf : ∀ r, (f r).Calls Sum.isLeft m) :
    Law.Calls (fun _ => true) (Box.run early S A (Sim.serve shown img B >>= f)) (n + (2 * G.ρ.G + 2 ^ 19) * (holders G * G.ρ.Qa) + m) := by
  rw [Box.run, beside_eq, serve_seq]
  refine calls_map (calls_after (m := m) (spends_mono (pays_serve (m := m) shown img h nofun) ?_ fun _ _ _ l l' => l'.trans l) fun r => ?_)
  · have := due_start (s := ⟨none, .empty, fun _ => none, [], false⟩)
      (a := att (S := S) ⟨fun _ => .empty, fun _ => none, fun _ => none, S.start⟩) h1 h2 fun _ => rfl
    omega
  have := Prog.Calls.serve (o := Sum.isLeft) (o' := fun _ => true) (k := 1) (h := passOn (Box.answer early S A))
    (fun x s => by cases x; exacts [(Prog.Calls.call_one _).map, .sample _ _]) (hf r.1) r.2
  rw [one_mul] at this
  exact this.law
end RimeCapped.Levers.Any.Count
