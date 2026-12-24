import Refine.Pingo.Statement.Guards
import Refine.Pingo.Proof.BoundChain
/-! # The tests that guard each reply in the bound forms -/
noncomputable section
namespace Refine.Pingo.Bound
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family} {α β δ : Type}

theorem need_ok {c : Prop} {e s a s'} (h : (need c e s).run = some (.ok (a, s'))) : c ∧ s' = s := by
  rw [run_need] at h; split at h <;> cases h; exact ⟨‹_›, rfl⟩
theorem ends_ok {x : Option β} {s v s'} (h : (ends x s).run = some (.ok (v, s'))) : x = some v ∧ s' = s := by
  rw [run_ends] at h; cases x <;> cases h; exact ⟨rfl, rfl⟩
theorem done_ok {s v s'} (h : (done s).run = some (.ok (v, s'))) : s = [] := by
  rw [run_done] at h; split at h <;> cases h; assumption
theorem num_ok {s v s'} (h : (num s).run = some (.ok (v, s'))) : s' = s.drop 2 ∧ 2 ≤ s.length := by
  rw [run_num] at h; split at h <;> cases h; exact ⟨rfl, ‹_›⟩
theorem attempt_long (K : Signer Γ) {s k s'} (e : (K.attempt s).run = some (.ok (k, s'))) : 2 ≤ s.length := by
  obtain ⟨_, _, e1, -⟩ := bind_ok e
  exact (num_ok e1).2
theorem attempt_lt (K : Signer Γ) {s k s'} (e : (K.attempt s).run = some (.ok (k, s'))) : k < K.size :=
  (show Yields K.attempt (· < K.size) from .bind fun _ => .then (needs _ _) fun _ g => .pure g) _ _ e
theorem reads_within {b : Bytes} {p : P β} {s v s'} (e : (within b p s).run = some (.ok (v, s'))) : Reads (within b p) [] v := by
  refine ⟨[], ?_⟩
  rw [run_within] at e ⊢
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
  rw [e1]
  rcases y with _ | y
  · cases e2
  · simp only [Option.map_some] at e2 ⊢
    split at e2 <;> cases e2
    rw [if_pos ‹_›]

/-- p never refuses on the signer's own values. -/
def Clean (p : P β) : Prop := ∀ s, (p s).run ≠ some (.error .Own)
theorem Clean.pure (a : β) : Clean (pure a : P β) := fun _ => nofun
theorem Clean.bind {p : P β} {f : β → P δ} (hp : Clean p) (hf : ∀ a, Clean (f a)) : Clean (p >>= f) := fun s e => by
  rw [run_bind] at e
  obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases y with _ | y
  · cases e; exact hp s e1
  · exact hf _ _ e
theorem Clean.need (c : Prop) {e} (h : e ≠ .Own) : Clean (need c e) := fun s g => by
  rw [run_need] at g; split at g <;> cases g; exact h rfl
theorem Clean.orElse (x : Option β) : Clean (orElse .Refused x) := fun s g => by rw [run_orElse] at g; cases x <;> cases g
theorem Clean.num : Clean num := fun s g => by rw [run_num] at g; split at g <;> cases g
theorem Clean.done : Clean done := fun s g => by rw [run_done] at g; split at g <;> cases g
theorem Clean.each {p : P β} (hp : Clean p) : ∀ l : List ℕ, Clean (l.mapM fun _ => p)
  | [] => .pure _
  | _ :: l => by rw [List.mapM_cons]; exact hp.bind fun _ => (each hp l).bind fun _ => .pure _
theorem Clean.pass {p : P β} {f : β → P δ} {s z} (hp : Clean p) (e : ((p >>= f) s).run = some z) (g : z.isOk ∨ z = .error .Own) :
    ∃ a s', (p s).run = some (.ok (a, s')) ∧ (f a s').run = some z := by
  rw [run_bind] at e
  obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases y with _ | y
  · cases e
    rcases g with g | g
    · cases g
    · cases g; exact absurd e1 (hp s)
  · exact ⟨_, _, e1, e⟩

theorem plain_called (K : Signer Γ) (O x tr b l a ct picks sent s z) (e : (K.prove O x tr b (.scored l a ct picks sent) s).run = some z)
    (g : z.isOk ∨ z = .error .Own) : Called K x b picks sent s := by
  unfold Signer.prove at e
  obtain ⟨_, _, e0, e⟩ := (Clean.orElse _).pass e g
  rw [(some_of e0).2] at e
  obtain ⟨k, _, e1, e⟩ := (show Clean K.attempt from Clean.num.bind fun _ => (Clean.need _ (e := .Refused) nofun).bind fun _ => .pure _).pass e g
  have lt := attempt_lt K e1
  obtain ⟨rfl, rfl⟩ := attempt_is K e1
  obtain ⟨o, _, e2, e⟩ := (show Clean (many Γ.row.active score') from
    Clean.each (Clean.num.bind fun _ => (Clean.need _ (e := .Malformed) nofun).bind fun _ => .pure _) _).pass e g
  obtain ⟨_, _, -, e⟩ := Clean.done.pass e g
  obtain ⟨i, _, e4, e⟩ := (Clean.orElse _).pass e g
  obtain ⟨c, _, e5, e⟩ := (Clean.orElse _).pass e g
  obtain ⟨_, _, e6, -⟩ := (Clean.need _ (e := .Refused) nofun).pass e g
  have h := (need_ok e6).1
  exact ⟨lt, by rw [(some_of e5).1]; rfl, o, ⟨_, e2⟩, h.2, i, (some_of e4).1, h.1⟩

/-! ## The proofs of Answer -/

theorem scores_ok : ∀ (l : List ℕ) {s o s'}, ((l.mapM fun _ => score' : P _) s).run = some (.ok (o, s')) → s' = s.drop (2 * l.length) ∧ 2 * l.length ≤ s.length
  | [], _, _, _, e => by cases e; exact ⟨rfl, Nat.zero_le _⟩
  | _ :: l, s, _, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨_, _, e1, e⟩ := bind_ok e
    obtain ⟨_, _, e2, e⟩ := bind_ok e
    cases e
    obtain ⟨_, _, e3, e1⟩ := bind_ok e1
    obtain ⟨_, _, e4, e1⟩ := bind_ok e1
    cases e1
    obtain ⟨-, rfl⟩ := need_ok e4
    obtain ⟨rfl, h⟩ := num_ok e3
    obtain ⟨rfl, g⟩ := scores_ok l e2
    rw [List.length_drop] at g
    rw [List.drop_drop, List.length_cons]
    exact ⟨by congr 1; omega, by omega⟩

/-- A list of slots, each of which gives its kept proof after a test or reads n bytes. -/
theorem slots_ok {ι : Type} (g : ι → Option Proved) (C : ι → Proved → Prop) (n : ℕ) (f : ι → P Bytes)
    (hf : ∀ a s v s', (f a s).run = some (.ok (v, s')) → (∀ p, g a = some p → C a p ∧ v = p.proof ∧ s' = s) ∧
      (g a = none → v = s.take n ∧ s' = s.drop n ∧ n ≤ s.length)) : ∀ (l : List ι) {s ps s'}, ((l.mapM f : P _) s).run = some (.ok (ps, s')) →
    s' = s.drop (n * l.countP fun a => (g a).isNone) ∧ n * (l.countP fun a => (g a).isNone) ≤ s.length ∧ ∀ i a, l[i]? = some a →
      ps[i]! = (g a).elim ((s.drop (n * (l.take i).countP fun a => (g a).isNone)).take n) (·.proof) ∧ ∀ p, g a = some p → C a p
  | [], _, _, _, e => by cases e; exact ⟨rfl, Nat.zero_le _, nofun⟩
  | c :: l, s, _, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨v, t, e1, e⟩ := bind_ok e
    obtain ⟨vs, _, e2, e⟩ := bind_ok e
    cases e
    obtain ⟨h1, h2, h3⟩ := slots_ok g C n f hf l e2
    obtain ⟨a1, a2⟩ := hf _ _ _ _ e1
    cases hc : g c with
    | some p =>
      obtain ⟨b1, rfl, rfl⟩ := a1 p hc
      have z (u : List ι) : (c :: u).countP (fun a => (g a).isNone) = u.countP fun a => (g a).isNone := List.countP_cons_of_neg (by simp [hc])
      rw [z]
      refine ⟨h1, h2, fun i a h => ?_⟩
      cases i with
      | zero => cases h; rw [hc]; exact ⟨rfl, fun q e => by cases e; exact b1⟩
      | succ i => rw [List.take_succ_cons, z]; exact h3 i a h
    | none =>
      obtain ⟨rfl, rfl, b3⟩ := a2 hc
      have z (u : List ι) : (c :: u).countP (fun a => (g a).isNone) = (u.countP fun a => (g a).isNone) + 1 := List.countP_cons_of_pos (by simp [hc])
      rw [z, Nat.mul_succ]
      rw [List.length_drop] at h2
      refine ⟨by rw [h1, List.drop_drop, Nat.add_comm], by omega, fun i a h => ?_⟩
      cases i with
      | zero => cases h; rw [hc]; exact ⟨rfl, nofun⟩
      | succ i =>
        rw [List.take_succ_cons, z, Nat.mul_succ, Nat.add_comm _ n, ← List.drop_drop]
        exact h3 i a h

theorem checked_of (K : Signer Γ) (O x tr m b w n len own) {q k s₁ hash s₂ o s₃ proofs s₄ u s₅}
    (e1 : (K.attempt q).run = some (.ok (k, s₁))) (e2 : (take 48 s₁).run = some (.ok (hash, s₂)))
    (e3 : (many Γ.row.active score' s₂).run = some (.ok (o, s₃)))
    (e4 : (((List.finRange _).mapM fun a : Slot Γ => match if Γ.seat K.j b a = K.j then own else none with
      | some (p : Proved) => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
      | none => take len : P _) s₃).run = some (.ok (proofs, s₄)))
    (e5 : (done s₄).run = some (.ok (u, s₅))) (win : K.Window x b k o)
    (h : ∀ a, Rooted K x m b w n k a proofs[a.val]! ∧ (ownAt K b own a = none → ∃ t ∈ O.twist tr b k (K.party (Γ.seat K.j b a)), O.void t = false)) :
    Checked K O x tr m b w n len (own, q) := by
  have lt := attempt_lt K e1
  have l1 := attempt_long K e1
  obtain ⟨rfl, rfl⟩ := attempt_is K e1
  obtain ⟨-, rfl, rfl, l2⟩ := take_length e2
  obtain ⟨rfl, l3⟩ := scores_ok _ e3
  obtain ⟨rfl, l4, g⟩ := slots_ok (ownAt K b own) (fun a p => number (q.take 2) = p.k ∧ (q.drop 2).take 48 = p.hash ∧ o[a.val]! = p.sent) len _
    (fun a s v s' e => by
      cases hc : ownAt K b own a with
      | some p =>
        rw [show (if Γ.seat K.j b a = K.j then own else none) = some p from hc] at e
        obtain ⟨_, _, c, e⟩ := bind_ok e
        cases e
        exact ⟨fun _ g => by cases g; exact ⟨(need_ok c).1, rfl, (need_ok c).2⟩, nofun⟩
      | none =>
        rw [show (if Γ.seat K.j b a = K.j then own else none) = none from hc] at e
        exact ⟨nofun, fun _ => (take_length e).2⟩) _ e4
  have l5 := congrArg List.length (done_ok e5)
  simp only [List.length_drop, List.length_range, List.length_nil] at l2 l3 l4 l5
  rw [List.drop_drop] at e3
  refine ⟨lt, ?_, o, ⟨_, e3⟩, win, fun a => ?_⟩
  · show q.length = _
    rw [offset, List.take_of_length_le (by simp)]
    dsimp only
    omega
  · obtain ⟨g1, g2⟩ := g a.val a (by simp)
    obtain ⟨h1, h2⟩ := h a
    simp only [List.drop_drop, List.length_range] at g1
    refine ⟨?_, ?_⟩
    · rw [g1] at h1
      exact h1
    · show match ownAt K b own a with | some p => _ | none => _
      cases hc : ownAt K b own a with
      | some p => exact g2 p hc
      | none => exact h2 hc

def ownOf : Block → Option Proved
  | .proved p => some p
  | _ => none
theorem plain_check (K : Signer Γ) (O x tr m b own ct k hash o a proof s r) (c : (Signer.check K O x tr m b own ct k hash o a proof s).run = some (.ok r)) :
    Rooted K x m b (Signer.entryWidths Γ) 258 k a proof ∧ (ownAt K b own a = none → ∃ t ∈ O.twist tr b k (K.party (Γ.seat K.j b a)), O.void t = false) := by
  unfold Signer.check at c
  obtain ⟨⟨salt, path, masked, v⟩, _, c1, c⟩ := bind_ok c
  obtain ⟨_, _, c2, c⟩ := bind_ok c
  refine ⟨⟨salt, path, masked, v, reads_within c1, (need_ok c2).1⟩, fun ne => ?_⟩
  rw [show (if Γ.seat K.j b a = K.j then own else none) = none from ne] at c
  obtain ⟨t, _, c4, c⟩ := bind_ok c
  obtain ⟨_, _, c5, -⟩ := bind_ok c
  exact ⟨_, (ends_ok c4).1, (need_ok c5).1⟩
theorem late_check (K : Signer Γ) (O x tr m b own ct k hash o a proof s r) (c : (Late.check K O x tr m b own ct k hash o a proof s).run = some (.ok r)) :
    Rooted K x m b (Late.widths Γ) 274 k a proof ∧ (ownAt K b own a = none → ∃ t ∈ O.twist tr b k (K.party (Γ.seat K.j b a)), O.void t = false) := by
  unfold Late.check at c
  obtain ⟨⟨salt, path, masked, v⟩, _, c1, c⟩ := bind_ok c
  obtain ⟨_, _, c2, c⟩ := bind_ok c
  refine ⟨⟨salt, path, masked, v, reads_within c1, (need_ok c2).1⟩, fun ne => ?_⟩
  rw [show (if Γ.seat K.j b a = K.j then own else none) = none from ne] at c
  obtain ⟨t, _, c4, c⟩ := bind_ok c
  obtain ⟨_, _, c5, -⟩ := bind_ok c
  exact ⟨_, (ends_ok c4).1, (need_ok c5).1⟩
theorem plain_checked (K : Signer Γ) (O x tr m b y q r) (e : (Signer.answer K O x tr m b y q).run = some (.ok r)) :
    Checked K O x tr m b (Signer.entryWidths Γ) 258 K.proofLength (ownOf y, q) := by
  unfold Signer.answer at e
  cases y <;> first | cases e | skip
  all_goals
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨k, _, e1, e⟩ := bind_ok e
    obtain ⟨h, _, e2, e⟩ := bind_ok e
    obtain ⟨o, _, e3, e⟩ := bind_ok e
    obtain ⟨proofs, _, e4, e⟩ := bind_ok e
    obtain ⟨_, _, e5, e⟩ := bind_ok e
    obtain ⟨_, _, e6, e⟩ := bind_ok e
    obtain ⟨_, _, e7, -⟩ := bind_ok e
    refine checked_of K O x tr m b _ _ _ _ e1 e2 e3 e4 e5 (need_ok e6).1 fun a => ?_
    obtain ⟨_, _, c⟩ := each_ok _ _ e7 a (List.mem_finRange a)
    exact plain_check K O x tr m b _ _ _ _ _ a _ _ _ c
theorem late_checked (K : Signer Γ) (O x tr m b y q r) (e : (Late.answered K O x tr m b y q).run = some (.ok r)) :
    Checked K O x tr m b (Late.widths Γ) 274 (Late.proofLength K) (ownOf y, q) := by
  unfold Late.answered at e
  cases y <;> first | cases e | skip
  all_goals
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨k, _, e1, e⟩ := bind_ok e
    obtain ⟨h, _, e2, e⟩ := bind_ok e
    obtain ⟨o, _, e3, e⟩ := bind_ok e
    obtain ⟨proofs, _, e4, e⟩ := bind_ok e
    obtain ⟨_, _, e5, e⟩ := bind_ok e
    obtain ⟨_, _, e6, e⟩ := bind_ok e
    obtain ⟨_, _, e7, -⟩ := bind_ok e
    refine checked_of K O x tr m b _ _ _ _ e1 e2 e3 e4 e5 (need_ok e6).1 fun a => ?_
    obtain ⟨_, _, c⟩ := each_ok _ _ e7 a (List.mem_finRange a)
    exact late_check K O x tr m b _ _ _ _ _ a _ _ _ c

/-- Both forms of Answer pass the block kept and a part of their request on to a step of the plain kind. -/
theorem passed_on (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) (x : Pool) (tr m b s) (hb : b < 2 ^ 16) (kept q s' r n)
    (hq : q = (two b ++ s).take n)
    (e : ((ends (Pingo.blocking f q (.ready { x with blocks := x.blocks.set b kept } tr m)) >>= fun z => (match z with
      | (.ok out, _) => pure (out, Held.used)
      | (.error e, _) => throw e : P (Bytes × Held))) s').run = some (.ok r)) :
    2 ≤ n ∧ ∃ r, (f { x with blocks := x.blocks.set b kept } tr m b kept (s.take (n - 2))).run = some (.ok r) := by
  subst hq
  obtain ⟨z, _, e2, e⟩ := bind_ok e
  replace e2 := (ends_ok e2).1
  rcases z with ⟨_ | out, t⟩
  · cases e
  simp only [Pingo.blocking] at e2
  split_ifs at e2 with c1 c2
  · cases e2
  · cases e2
  have n2 : 2 ≤ n := by simp only [List.length_take] at c1; omega
  have eb : number (((two b ++ s).take n).take 2) = b := by
    rw [List.take_take, Nat.min_eq_left n2, List.take_left' (two_length b), Pl.number_two hb]
  have ed : ((two b ++ s).take n).drop 2 = s.take (n - 2) := by rw [List.drop_take, List.drop_left' (two_length b)]
  rw [eb, ed] at e2
  rw [eb] at c2
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e2
  rw [getElem!_pos _ b (by omega), List.getElem_set_self] at e1
  rcases y with _ | y
  · cases e2
  · exact ⟨n2, _, e1⟩
theorem salt_is (b) (s : Bytes) (h : 2 ≤ s.length - 30) : (two b ++ s).drop (s.length - 30) = s.drop (s.length - 32) := by
  rw [List.drop_append, List.drop_of_length_le (by rw [two_length]; exact h), two_length, List.nil_append, Nat.sub_sub]

/-! ## The string under the seal -/

theorem listed_length (v y) : (listed v y).length = 19 := by simp [listed]
theorem parts_length (K : Signer Γ) (salt nm : Bytes) (l k w masked) (fs : List F) (hs : salt.length = 32) (h : fs.length = 19) :
    (salt ++ (K.pathOf nm l k).flatMap List.ofFn ++ putSigned w masked ++ fs.flatMap putF).length = 32 + 64 * K.depth + (w.sum + 7) / 8 + 32 * 19 := by
  simp [List.length_flatMap, Pl.pathOf_eq, Pl.pathF_length, Pl.putF_length, hs, h]
  omega
theorem plain_length (K : Signer Γ) (O x tr b l a ct picks sent s r z) (e : (K.prove O x tr b (.scored l a ct picks sent) s).run = some (.ok r))
    (hz : a[number (s.take 2)]? = some z) (hs : z.salt.length = 32) : r.1.1.length = K.proofLength := by
  unfold Signer.prove at e
  obtain ⟨_, _, e0, e⟩ := bind_ok e
  rw [(some_of e0).2] at e
  obtain ⟨k, _, e1, e⟩ := bind_ok e
  obtain ⟨rfl, rfl⟩ := attempt_is K e1
  iterate 6 obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨_, _, e8, e⟩ := bind_ok e
  cases hz.symm.trans (some_of e8).1
  iterate 2 obtain ⟨_, _, -, e⟩ := bind_ok e
  cases e
  exact parts_length K _ _ _ _ _ _ _ hs (listed_length _ _)
theorem sealed_of (K : Signer Γ) (b π n) (a : List Attempt) (ct k o z h w y v lf) (hz : a[k]? = some z)
    (hl : z.salt.length = 32 → ∀ t, π = some t → t.length = n) (hv : v.isSome = π.isSome) :
    Sealed K b π n a ct k o (passes K b ct k ++ xor (π.getD (.replicate n 0)) (read (stream cshake "pingo/seal"
      [ct, two k, two (K.party K.j), two o, [if π.isSome then 255 else 0], (others K).flatMap fun p => pass K p ct k p K.j]) 0
        (π.getD (.replicate n 0)).length), .sealed ⟨ct, k, h, o, (π.getD (.replicate n 0)).drop 32, w, y⟩ v lf) := by
  refine ⟨rfl, ⟨_, v, lf, rfl, rfl, hv⟩, z, hz, fun hs => ?_⟩
  cases π with
  | none => exact List.length_replicate
  | some t => exact hl hs t rfl

theorem bind_of {x : Option α} {a} {f : α → Option β} (h : x = some a) : (x >>= f) = f a := by subst h; rfl
theorem late_made (K : Signer Γ) (O : Outside) (x : Pool) (tr b l) (a : List Attempt) (ct) (picks : List (Option (Pick × ℤ))) (sent : List ℕ) (s : Bytes) {part i c n w z F ρ}
    (h0 : K.part (b % Γ.turns) = some part) (h1 : K.slot b = some i) (h2 : picks[number (s.take 2)]! = some (c, n))
    (h3 : O.twist tr b (number (s.take 2)) (K.party K.j) = some w) (h4 : a[number (s.take 2)]? = some z) (h5 : Late.fixes K O x.pid b = some F)
    (h6 : F[number (s.take 2)]?.map (·.2.1) = some ρ) : lateMade K O x tr b l a ct picks sent s =
    let k := number (s.take 2)
    let P := Signer.publicOf O (fun i => (c.c.val[i.val]!).val) w sent[k]!
    let r := Relation.masks K.j (K.masks x.pid b ct k i)
    let nm := input x.pid [b, K.party K.j]
    (Late.entriesOf ⟨part.2, fun t => Signer.leafOf z.fixed (.dir t), Signer.leafOf z.fixed .u, z.latent.rho.val, n, r.sums⟩ Γ.row P (Late.rounded ρ)).bind fun val =>
      let masked := Late.leaf K x.pid b z.fixed ρ ++ (order (Sum.elim (val.masked r).leaf (val.masked r).later)).drop 258
      if ∀ i < 327, Relation.Fits (Late.widths Γ)[i]! masked[i]! then some (z.salt ++ (K.pathOf nm l k).flatMap List.ofFn ++ putSigned (Late.widths Γ) masked ++
        (Late.foldingOf Γ.row P (statement nm ct k ((bytes c.c_tilde.val).take 48)) (val.map Int.cast) (Late.rounded ρ ·) masked
          ((List.range 19).map fun i => value (without K.j (K.foldPieces ct k K.j i)))).flatMap putF) else none := by
  unfold lateMade
  exact (bind_of h0).trans <| (bind_of h1).trans <| (bind_of h2).trans <| (bind_of h3).trans <| (bind_of h4).trans <| (bind_of h5).trans <| (bind_of h6).trans rfl

theorem passes_on (K : Signer Γ) (O x tr b ct s r) (e : (prove K O x tr b (.approved ct) s).run = some (.ok r)) :
    number (s.take 2) < K.size ∧ s.length = 2 ∧ r.1 = (passes K b ct (number (s.take 2)), .passed ct (number (s.take 2))) := by
  unfold prove at e
  obtain ⟨k, _, e1, e⟩ := bind_ok e
  have lt := attempt_lt K e1
  have l1 := attempt_long K e1
  obtain ⟨rfl, rfl⟩ := attempt_is K e1
  obtain ⟨_, _, e2, e⟩ := bind_ok e
  cases e
  have := congrArg List.length (done_ok e2)
  simp only [List.length_drop, List.length_nil] at this
  exact ⟨lt, by omega, rfl⟩

theorem guards : Guards := by
  intro Γ K O x tr m b s r
  refine ⟨fun u v => ⟨fun e => ?_, fun l a sd cm e => ?_⟩, fun l a ct mu cms padded e => ?_, fun f hf ct e => ?_,
    fun l a ct picks sent => ⟨fun e => ?_, fun e => ?_⟩, fun y hb => ⟨fun e => ?_, fun e => ?_⟩⟩
  · unfold reveal at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    rw [(need_ok e0).2] at e
    obtain ⟨cms, _, e1, e⟩ := bind_ok e
    obtain ⟨-, rfl, rfl, l1⟩ := take_length e1
    obtain ⟨sum, _, e2, e⟩ := bind_ok e
    obtain ⟨-, rfl, rfl, l2⟩ := take_length e2
    obtain ⟨_, _, e3, e⟩ := bind_ok e
    cases e
    have l3 := congrArg List.length (done_ok e3)
    simp only [List.length_drop, List.length_nil] at l2 l3
    rw [List.take_of_length_le (i := 64) (by rw [List.length_drop]; omega)]
    exact ⟨(need_ok e0).1, by omega, rfl⟩
  · unfold reveal at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    rw [(need_ok e0).2] at e
    obtain ⟨cms, _, e1, e⟩ := bind_ok e
    obtain ⟨-, rfl, rfl, l1⟩ := take_length e1
    obtain ⟨padded, _, e2, e⟩ := bind_ok e
    obtain ⟨-, rfl, rfl, l2⟩ := take_length e2
    obtain ⟨_, _, e3, e⟩ := bind_ok e
    obtain ⟨i, _, e4, e⟩ := bind_ok e
    obtain ⟨_, _, e5, e⟩ := bind_ok e
    cases e
    have l3 := congrArg List.length (done_ok e3)
    simp only [List.length_drop, List.length_nil] at l2 l3
    rw [List.take_of_length_le (i := K.size * 1920) (by rw [List.length_drop]; omega)]
    exact ⟨(need_ok e0).1, by omega, ⟨i, (some_of e4).1, (need_ok e5).1⟩, rfl⟩
  · unfold score at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    rw [(some_of e0).2] at e
    obtain ⟨sds, _, e1, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, e5, -⟩ := bind_ok e
    unfold opened at e5
    obtain ⟨_, _, -, e5⟩ := bind_ok e5
    obtain ⟨_, _, e6, -⟩ := bind_ok e5
    exact ⟨sds, ⟨_, e1⟩, (need_ok e6).1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    exacts [passes_on K O x tr b ct s r e, passes_on K O x tr b ct s r e]
  · unfold prove at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨⟨proof, good⟩, _, e1, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨t, _, ht, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    cases e
    rw [run_catch, run_map] at e1
    cases h : (K.prove O x tr b (.scored l a ct picks sent) s).run with
    | none => rw [h] at e1; cases e1
    | some z =>
      rw [h] at e1
      rcases z with z | z
      · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at e1
        split at e1
        · cases e1
          refine ⟨plain_called K O x tr b l a ct picks sent s _ h (.inr (by subst_vars; rfl)), ?_⟩
          rw [show made K O x tr b l a ct picks sent s = none by rw [made, h]]
          exact sealed_of K b none _ a ct _ _ t _ _ _ _ _ (some_of ht).1 (fun _ => nofun) rfl
        · cases e1
      · cases e1
        refine ⟨plain_called K O x tr b l a ct picks sent s _ h (.inl rfl), ?_⟩
        rw [show made K O x tr b l a ct picks sent s = some z.1.1 by rw [made, h]]
        exact sealed_of K b (some z.1.1) _ a ct _ _ t _ _ _ _ _ (some_of ht).1
          (fun hs _ g => by cases g; exact plain_length K O x tr b l a ct picks sent s z t h (some_of ht).1 hs) rfl
  · unfold Late.prove at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    rw [(some_of e0).2] at e
    obtain ⟨k, _, e1, e⟩ := bind_ok e
    have lt := attempt_lt K e1
    obtain ⟨rfl, rfl⟩ := attempt_is K e1
    obtain ⟨o, _, e2, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨i, _, e4, e⟩ := bind_ok e
    obtain ⟨⟨c, n⟩, _, e5, e⟩ := bind_ok e
    obtain ⟨_, _, e6, e⟩ := bind_ok e
    obtain ⟨_, _, e7, e⟩ := bind_ok e
    obtain ⟨t, _, e8, e⟩ := bind_ok e
    obtain ⟨_, _, e9, e⟩ := bind_ok e
    obtain ⟨_, _, e10, e⟩ := bind_ok e
    cases e
    have h := (need_ok e6).1
    refine ⟨⟨lt, by rw [(some_of e5).1]; rfl, o, ⟨_, e2⟩, h.2, i, (some_of e4).1, h.1⟩, ?_⟩
    rw [late_made K O x tr b l a ct picks sent s (some_of e0).1 (some_of e4).1 (some_of e5).1 (ends_ok e7).1 (some_of e8).1 (ends_ok e9).1 (some_of e10).1]
    refine sealed_of K b _ _ a ct _ _ t _ _ _ _ _ (some_of e8).1 (fun hs y g => ?_) (Option.isSome_map ..)
    obtain ⟨val, -, g⟩ := Option.bind_eq_some_iff.1 g
    rw [← Option.some.inj (Option.ite_none_right_eq_some.1 g).2]
    exact parts_length K _ _ _ _ _ _ _ hs (listed_length _ _)
  · unfold answer at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨_, _, -, e⟩ := bind_ok e
    cases y <;> first | cases e | skip
    · obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, e1, e⟩ := bind_ok e
      cases e1
      obtain ⟨-, r, h⟩ := passed_on _ x tr m b s hb _ _ _ r _ List.take_length.symm e
      rw [List.length_append, two_length, Nat.add_sub_cancel_left, List.take_length] at h
      exact plain_checked K O _ tr m b _ _ r h
    · obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, e1, e⟩ := bind_ok e
      cases e1
      obtain ⟨n2, r, h⟩ := passed_on _ x tr m b s hb _ _ _ r _ rfl e
      rw [salt_is b s n2, Nat.sub_sub] at h
      exact plain_checked K O _ tr m b _ _ r h
  · unfold Late.answer at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨_, _, -, e⟩ := bind_ok e
    cases y <;> first | cases e | skip
    · obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, e1, e⟩ := bind_ok e
      cases e1
      obtain ⟨-, r, h⟩ := passed_on _ x tr m b s hb _ _ _ r _ List.take_length.symm e
      rw [List.length_append, two_length, Nat.add_sub_cancel_left, List.take_length] at h
      exact late_checked K O _ tr m b _ _ r h
    · obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, e1, e⟩ := bind_ok e
      cases e1
      obtain ⟨n2, r, h⟩ := passed_on _ x tr m b s hb _ _ _ r _ rfl e
      rw [salt_is b s n2, Nat.sub_sub] at h
      exact late_checked K O _ tr m b _ _ r h

/-! ## The draws of Commit -/

/-- A fold that appends one value at each index, from one place of a stream to the next. -/
theorem fold_chain (g : List β × ℕ → α × ℕ → Option (List β × ℕ)) (Q : α → ℕ → β → ℕ → ℕ → Prop)
    (hg : ∀ y z y', g y z = some y' → ∃ t, y'.1 = y.1 ++ [t] ∧ Q z.1 z.2 t y.2 y'.2) :
    ∀ (l : List α) n y y', (l.zipIdx n).foldlM g y = some y' → ∃ (ys : List β) (pos : ℕ → ℕ), y'.1 = y.1 ++ ys ∧ ys.length = l.length ∧ pos 0 = y.2 ∧
      ∀ k, ∀ t ∈ ys[k]?, ∃ c ∈ l, Q c (n + k) t (pos k) (pos (k + 1))
  | [], _, y, _, e => by cases e; exact ⟨[], fun _ => y.2, by simp, rfl, rfl, nofun⟩
  | c :: l, n, y, y', e => by
    rw [List.zipIdx_cons, List.foldlM_cons] at e
    obtain ⟨w, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, ht, q⟩ := hg _ _ _ e1
    obtain ⟨ys, pos, h1, h2, h3, h4⟩ := fold_chain g Q hg l (n + 1) w y' e
    refine ⟨t :: ys, fun k => k.casesOn y.2 pos, by rw [h1, ht]; simp, by simp [h2], rfl, fun k u hu => ?_⟩
    cases k with
    | zero => cases hu; exact ⟨c, List.mem_cons_self, by show Q c n _ y.2 (pos 0); rw [h3]; exact q⟩
    | succ k =>
      obtain ⟨d, hd, g⟩ := h4 k u hu
      exact ⟨d, List.mem_cons_of_mem _ hd, by rw [← Nat.add_assoc, Nat.add_right_comm]; exact g⟩
theorem draws_all {draw : ℕ → Option (α × ℕ)} {R : α → Prop} (hP : ∀ i x, draw i = some x → R x.1) :
    ∀ {n i : ℕ} {p}, Glaze.draws draw n i = some p → p.1.length = n ∧ ∀ x ∈ p.1, R x
  | 0, i, p, h => by cases h; simp
  | n + 1, i, p, h => by
    unfold Glaze.draws at h
    obtain ⟨⟨xs, j⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨x, k⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨l, a⟩ := draws_all hP h1
    refine ⟨by simpa using l, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact a y hy
    · cases List.mem_singleton.1 hy; exact hP _ _ h2

theorem veiled : Veiled := by
  intro Γ K O D x tr b u l s r e
  unfold Late.commit at e
  iterate 3 obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨fixed, _, e0, e⟩ := bind_ok e
  obtain ⟨y, _, e1, e⟩ := bind_ok e
  cases e
  obtain ⟨d, g0, rfl⟩ := Option.map_eq_some_iff.1 (ends_ok e0).1
  obtain ⟨l0, s0⟩ := draws_all (R := fun z => z.2.2.length = 32) (fun i z g => by
    obtain ⟨_, -, g⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨_, -, g⟩ := Option.bind_eq_some_iff.1 g
    cases g
    exact List.length_ofFn) g0
  obtain ⟨ys, pos, h1, h2, h3, h4⟩ := fold_chain _ (fun (c : latent.Fixed × List ℤ × Bytes) k (t : Attempt × List ℕ) i j => t.1.salt = c.2.2 ∧
    ∃ v ∈ Late.veilOf K ((List.finRange _).map (Γ.seat K.j b)) (input x.pid [b, k]),
      D.nonce (b % Γ.turns) t.1.latent v (K.draws x.pid b 5 (tr ++ u)) i = some ((t.1.nonce, t.2), j)) (fun y z y' g => by
    obtain ⟨w, -, g⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨v, g1, g⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨n, g2, g⟩ := Option.bind_eq_some_iff.1 g
    cases g
    exact ⟨_, rfl, rfl, v, g1, g2⟩) d.1 0 _ _ (ends_ok e1).1
  rw [List.nil_append] at h1
  refine ⟨y.1, pos, rfl, by rw [h1, h2, l0], h3, fun k z hz => ?_⟩
  obtain ⟨c, hc, g1, g2⟩ := h4 k z (h1 ▸ hz)
  rw [Nat.zero_add] at g2
  exact ⟨g1 ▸ s0 c hc, g2⟩

theorem salted : Salted := by
  intro Γ K O x tr b u l s r e
  unfold commit at e
  iterate 3 obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨fixed, _, e0, e⟩ := bind_ok e
  obtain ⟨y, _, e1, e⟩ := bind_ok e
  cases e
  obtain ⟨d, g0, rfl⟩ := Option.map_eq_some_iff.1 (ends_ok e0).1
  obtain ⟨l0, s0⟩ := draws_all (R := fun z => z.2.length = 32) (fun i z g => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 g
    exact List.length_ofFn) g0
  obtain ⟨ys, pos, h1, h2, -, h4⟩ := fold_chain _ (fun (c : latent.Fixed × Bytes) _ (t : Attempt × List ℕ) _ _ => t.1.salt = c.2) (fun y z y' g => by
    obtain ⟨w, -, g⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨v, -, g⟩ := Option.bind_eq_some_iff.1 g
    obtain ⟨n, -, g⟩ := Option.bind_eq_some_iff.1 g
    cases g
    exact ⟨_, rfl, rfl⟩) d.1 0 _ _ (ends_ok e1).1
  rw [List.nil_append] at h1
  refine ⟨_, _, _, rfl, by rw [List.length_map, h1, h2, l0], fun z hz => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
  obtain ⟨c, hc, g⟩ := h4 k t (h1 ▸ hk)
  exact g ▸ s0 c hc

end Refine.Pingo.Bound
