import MoulinMajority.Sealed.Adaptive.Moves.Witness.SignsCarry
import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Seats
/-! # A key is made, moved and used across falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Sealed.OnBytes.Moves.Making.Seen (seed Sent told_cons told_append Accepts accepts_append seen seen_mem start Whole whole_fits asked tB StoredAfter one code_one)
namespace Carry
abbrev told := MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.told
variable {A A' : MoulinMajority.Table Tri} {F : Party six → Option ℕ} {c : Old} {z z' : Both site kem six} {w : List (Party six × Said six)}

theorem runs_move {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {z : Both T K G} {i x} (h : z.Taken) (ac : ¬ z.w.log.Corrupt i → x.isLeft → ∀ t, ¬ z.w.log.Started i 0 t) :
    let y := stepAt T K o i (z.held i) x
    runs o (.ask (.step i 0 x) fun y => .ret (y.elim {} (·.1)) : Net T K G (Said G)) z =
      (y.1, if (z.d i).isSome then ⟨update z.d i (some y.2), z.w⟩ else ⟨z.d, z.w.log.add (.step i 0 x y.1 []), update z.w.state i y.2, z.w.shared⟩) := by
  have e : runs o (.ask (.step i 0 x) fun y => .ret (y.elim {} (·.1)) : Net T K G (Said G)) z = (((ran o (acting T K (.step i 0 x) z.d) z.w).1.1).elim {} (·.1),
      ⟨(ran o (acting T K (.step i 0 x) z.d) z.w).1.2, (ran o (acting T K (.step i 0 x) z.d) z.w).2⟩) := by
    unfold runs
    rw [show Prog.serve (acting T K) (.ask (.step i 0 x) fun y => .ret (y.elim {} (·.1)) : Net T K G (Said G)) z.d = acting T K (.step i 0 x) z.d >>= fun y => pure (y.1.elim {} (·.1), y.2) from rfl, ran_bind]; rfl
  rw [e, acting, Both.held]
  cases hd : z.d i with
  | none =>
    have up : ¬ z.w.log.Corrupt i := fun u => by simpa [hd] using (h i).1 u
    rw [Option.elim_none, ran_ask, answer_step, if_pos ⟨up, ac up⟩]; rfl
  | some s => rw [Option.elim_some, ran_map, ran_look]; rfl
abbrev upMove (x : Sit × (Command (MoulinMajority.Sessions.types Tri Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Making.Bid)) : Party six × (Command (types six Unit) ⊕ Bid) :=
  (x.1, Same.upBidden (G := six) (C := ∅) x.2)
abbrev upSaid (y : MoulinMajority.Sealed.OnBytes.Moves.Said Tri) : Said six := MoulinMajority.Sealed.OnBytes.Moves.Said.up (G := six) (C := ∅) y
variable (A A') in
/-- The static state c, where nobody falls, beside the state z and the words w. -/
structure Beside (c : Old) (z : Both site kem six) (w : List (Party six × Said six)) : Prop where
  (clean : ∀ i, ¬ c.log.Corrupt i) (fit : ∀ i, Fitted A A' (c.state i)) (taken : z.Taken) (held : ∀ i, z.held i = up (c.state i))
  back : ∀ i run x y n, .step i run x y n ∈ z.w.log.events → ∃ x₀ y₀ n₀, .step i run x₀ y₀ n₀ ∈ c.log.events ∧ x = Same.upBidden (G := six) (C := ∅) x₀ ∧ y = upSaid y₀
  forth : ∀ i run x y n, .step i run x y n ∈ c.log.events → (i, upSaid y) ∈ w ∧ (¬ z.w.log.Corrupt i → .step i run (Same.upBidden (G := six) (C := ∅) x) (upSaid y) [] ∈ z.w.log.events)
  line : ∀ i r, ¬ z.w.log.Corrupt i → ages (asRead z.w).log i r = MoulinMajority.Sealed.OnBytes.Moves.ages (seen c) i r
  filed : ∀ i, ¬ z.w.log.Corrupt i → ∀ r ∈ (z.held i).2.named, Filed z.w r.1 r.2.1
  made : ∀ i, (z.w.state i).1.2.made ⊆ (z.held i).1.2.made
  trusted : Trusted (asRead z.w).log
  gate : ∀ t rid, StoredAfter t rid (seen c) → Gate (MoulinMajority.Task.up (G := six) (C := ∅) t) rid (asRead z.w).log
theorem Filed.grows {G T K} {a b : Board T K G} {name key} (f : Filed a name key) (s : a.log.events <:+ b.log.events) : Filed b name key :=
  let ⟨_, _, _, _, _, m, e⟩ := f; ⟨_, _, _, _, _, s.subset m, e⟩
theorem Beside.fell {P} (h : Beside A A' c z w) (f : Fell P z z') (s : z.w.log.events <:+ z'.w.log.events) : Beside A A' c z' w :=
  have up {i} (u : ¬ z'.w.log.Corrupt i) : ¬ z.w.log.Corrupt i := fun v => u ((f.corrupt i).2 (.inl v))
  ⟨h.clean, h.fit, f.taken, fun i => (f.held i).trans (h.held i), fun _ _ _ _ _ m => h.back _ _ _ _ _ (f.step.1 m),
    fun _ _ _ _ _ m => ⟨(h.forth _ _ _ _ _ m).1, fun u => f.step.2 ((h.forth _ _ _ _ _ m).2 (up u))⟩, fun i r u => (f.ages i r).trans (h.line i r (up u)),
    fun i u r m => Filed.grows (h.filed i (up u) r (f.held i ▸ m)) s, fun i => by rw [f.state, f.held]; exact h.made i, trusted_grows h.trusted s fun _ _ _ _ _ m => .inl (f.step.1 m),
    fun t rid u => gate_grows (h.gate t rid u) s fun _ _ _ _ _ m => .inl (f.step.1 m)⟩
theorem ages_old (c : Old) (i x y st sh j r) : MoulinMajority.Sealed.OnBytes.Moves.ages (seen ⟨c.log.add (.step i 0 x y []), st, sh⟩) j r =
    (if i = j then adds (upSaid y) r else []) ++ MoulinMajority.Sealed.OnBytes.Moves.ages (seen c) j r := by
  have e : adds (upSaid y) r = ((y.mark.filter (·.2.1 = r)).map (·.2.2)).toList := by
    obtain ⟨_, _, _ | ⟨t, q, k⟩, _⟩ := y
    · rfl
    · show ((Option.filter (·.2.1 = r) (some (MoulinMajority.Task.up (G := six) (C := ∅) t, q, k))).map (·.2.2)).toList = _
      by_cases v : q = r <;> simp [Option.filter, v]
  rw [MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.seen_step, e]
  generalize seen c = l
  obtain ⟨_, _, _ | ⟨_, q, k⟩, _⟩ := y
  · simp [MoulinMajority.Sealed.OnBytes.Moves.ages, Log.add]
  · by_cases u : i = j <;> by_cases v : q = r <;> simp [MoulinMajority.Sealed.OnBytes.Moves.ages, Log.add, u, v, Option.filter]
theorem Beside.step (h : Beside A A' c z w) {i : Party six} {x} (ac : x.isLeft → ∀ t, ¬ c.log.Started i 0 t) (tr : ∀ u ∈ MoulinMajority.Sealed.OnBytes.Moves.Making.joining x, Filed z.w u.1 u.2.up) :
    ∃ y z', runs (lifted A A') (.ask (.step i 0 (Same.upBidden (G := six) (C := ∅) x)) fun y => .ret (y.elim {} (·.1)) : Net site kem six (Said six)) z = (y, z') ∧
      Beside A A' (eval (low A A') (MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.rule.answer (.step i 0 x) c)).2 z' (w ++ [((i : Party six), y)]) ∧
      ∀ j, (z'.w.log.Corrupt j ↔ z.w.log.Corrupt j) ∧ (z.w.log.Corrupt j → z'.w.state j = z.w.state j) := by
  obtain ⟨y, s', e, st, fit, ty⟩ := both_step (h.clean i) ac (h.fit i)
  have r := runs_move (o := lifted A A') (i := i) (x := Same.upBidden (G := six) (C := ∅) x) h.taken fun _ l t ⟨_, _, m⟩ => by
    obtain ⟨x₀, _, _, m, e, -⟩ := h.back _ _ _ _ _ m
    cases x₀
    exacts [ac (by cases x; exacts [rfl, nomatch l]) _ ⟨_, _, m⟩, nomatch e]
  obtain ⟨l, nl, sl⟩ := at_named (T := site) (K := kem) (o := lifted A A') (i := i) (z.held i) (Same.upBidden (G := six) (C := ∅) x)
  have md := at_made (T := site) (K := kem) (o := lifted A A') (i := i) (z.held i) (Same.upBidden (G := six) (C := ∅) x)
  rw [← h.held i] at st
  dsimp only at r
  rw [st] at r nl sl md
  rw [e]
  have clean (j) : ¬ (c.log.add (.step i 0 x y [])).Corrupt j := fun u => h.clean j ((List.mem_cons.1 u).resolve_left nofun)
  have fits (j) : Fitted A A' (update c.state i s' j) := by
    by_cases u : j = i
    · subst u; rw [update_self]; exact fit
    · rw [update_of_ne u]; exact h.fit j
  have ups (j : Party six) : up (update c.state i s' j) = if j = i then up s' else z.held j := by
    by_cases u : j = i
    · subst u; exact (congrArg up (update_self j s' c.state)).trans (if_pos rfl).symm
    · exact (congrArg up (update_of_ne u s' c.state)).trans ((h.held j).symm.trans (if_neg u).symm)
  have said {j run x' y' n} (m : .step j run x' y' n ∈ (c.log.add (.step i 0 x y [])).events) : (j, upSaid y') ∈ w ++ [((i : Party six), upSaid y)] :=
    (List.mem_cons.1 m).elim (fun u => by cases u; exact List.mem_append_right _ (.head _)) fun u => List.mem_append_left _ (h.forth _ _ _ _ _ u).1
  have less {t rid} (u : StoredAfter t rid (seen ⟨c.log.add (.step i 0 x y []), update c.state i s', c.shared⟩)) : StoredAfter t rid (seen c) :=
    fun l _ _ _ _ _ _ e => u (_ :: l) _ _ _ _ _ _ (congrArg (_ :: ·) e)
  by_cases d : (z.d i).isSome
  · have bad := (h.taken i).2 d
    have hd (j) : Both.held ⟨update z.d i (some (up s')), z.w⟩ j = if j = i then up s' else z.held j := by
      by_cases u : j = i
      · subst u; simp [Both.held]
      · simp [Both.held, u]
    rw [if_pos d] at r
    refine ⟨_, _, r, ⟨clean, fits, fun j => ?_, fun j => ?_, fun _ _ _ _ _ m => let ⟨_, _, _, m, e⟩ := h.back _ _ _ _ _ m; ⟨_, _, _, .tail _ m, e⟩, fun j _ _ _ _ m => ⟨said m, fun u => ?_⟩,
      fun j r u => ?_, fun j u r m => ?_, fun j => ?_, h.trusted, fun t rid u => h.gate t rid (less u)⟩, fun _ => ⟨.rfl, fun _ => rfl⟩⟩
    · by_cases u : j = i
      · subst u; simpa using bad
      · simpa only [update_of_ne u] using h.taken j
    · exact (hd j).trans (ups j).symm
    · exact (List.mem_cons.1 m).elim (fun v => by cases v; exact (u bad).elim) fun v => (h.forth _ _ _ _ _ v).2 u
    · exact (h.line j r u).trans ((ages_old c i x y _ _ j r).trans (congrArg (· ++ _) (if_neg fun v : i = j => u (v ▸ bad)))).symm
    · rw [hd, if_neg fun v : j = i => u (v ▸ bad)] at m; exact h.filed j u r m
    · rw [hd]; split_ifs with u
      exacts [List.Subset.trans (h.made j) (u ▸ md), h.made j]
  · have good : ¬ z.w.log.Corrupt i := fun v => d ((h.taken i).1 v)
    let z' : Both site kem six := ⟨z.d, z.w.log.add (.step i 0 (Same.upBidden (G := six) (C := ∅) x) (upSaid y) []), update z.w.state i (up s'), z.w.shared⟩
    have hd (j) : z'.held j = if j = i then up s' else z.held j := by
      by_cases u : j = i
      · subst u; rw [held_none (by exact d), if_pos rfl]; exact update_self ..
      · simp [z', Both.held, u]
    have same (j) : z'.w.log.Corrupt j ↔ z.w.log.Corrupt j := ⟨fun u => (List.mem_cons.1 u).resolve_left nofun, .tail _⟩
    have sub : z.w.log.events <:+ z'.w.log.events := List.suffix_cons ..
    rw [if_neg d] at r
    refine ⟨_, z', r, ⟨clean, fits, fun j => (same j).trans (h.taken j), fun j => ?_, fun _ _ _ _ _ m => ?_, fun j _ _ _ _ m => ⟨said m, fun u => ?_⟩, fun j r u => ?_, fun j u r m => ?_, fun j => ?_,
      trusted_grows h.trusted sub fun _ _ _ _ _ m => (List.mem_cons.1 m).symm.imp_right fun v u mu => ?_,
      fun t rid op => gate_grows (h.gate t rid (less op)) sub fun _ _ _ _ _ m => (List.mem_cons.1 m).symm.imp_right fun v key mk home => ?_⟩, fun j => ⟨same j, fun u => update_of_ne (by rintro rfl; exact good u) ..⟩⟩
    · exact (hd j).trans (ups j).symm
    · rcases List.mem_cons.1 m with v | m
      · cases v; exact ⟨_, _, _, .head _, rfl, rfl⟩
      · obtain ⟨_, _, _, m, e⟩ := h.back _ _ _ _ _ m; exact ⟨_, _, _, .tail _ m, e⟩
    · exact (List.mem_cons.1 m).elim (fun v => by cases v; exact .head _) fun v => .tail _ ((h.forth _ _ _ _ _ v).2 ((same j).not.1 u))
    · exact (ages_step ..).trans ((congrArg (_ ++ ·) (h.line j r ((same j).not.1 u))).trans (ages_old c i x y _ _ j r).symm)
    · rw [hd] at m; split_ifs at m with v
      · subst v
        exact (List.mem_append.1 (nl ▸ m)).elim (fun m => Filed.grows (h.filed j good _ m) sub) fun m => ⟨_, _, _, _, _, .head _, sl _ m⟩
      · exact Filed.grows (h.filed j ((same j).not.1 u) r m) sub
    · rw [hd]; split_ifs with u
      · subst u; exact fun _ m => (update_self j (up s') z.w.state ▸ m : _ ∈ (up s').1.2.made)
      · exact fun _ m => h.made j (update_of_ne u (up s') z.w.state ▸ m)
    · cases v
      obtain ⟨u₀, e₀, rfl⟩ := Option.map_eq_some_iff.1 mu
      exact tr u₀ (ty u₀ e₀)
    · cases v
      obtain ⟨k₀, e₀, rfl⟩ := Option.map_eq_some_iff.1 mk
      obtain ⟨⟨n, a⟩, b, all⟩ := op [] _ _ _ _ _ _ rfl k₀ e₀ home
      refine ⟨⟨n, congrArg (Option.map _) a⟩, b, fun j _ u k lt => ?_⟩
      obtain ⟨_, _, _, _, _, m, a, b⟩ := all j k lt
      obtain ⟨_, m, -⟩ := seen_mem.1 m
      exact ⟨_, _, _, _, _, read_step.2 ⟨_, (h.forth _ _ _ _ _ m).2 (read_bad.not.1 u), rfl⟩, congrArg (Option.map _) a, congrArg (MoulinMajority.Sealed.OnBytes.Word.up (G := six) (C := ∅)) b⟩
theorem Beside.run : ∀ (l : Sent) {n c z w}, Beside A A' c z w → Accepts (low A A') l c → (∀ x ∈ l, ∀ u ∈ MoulinMajority.Sealed.OnBytes.Moves.Making.joining x.2, Filed z.w u.1 u.2.up) →
    (∀ i, z.w.log.Corrupt i ↔ ∃ k ∈ F i, k < n) → ∃ w' z', runs (lifted A A') (relaying site kem F n (l.map upMove)) z = (w', z') ∧ Beside A A' (told (low A A') l c) z' (w ++ w') ∧
      z.w.log.events <:+ z'.w.log.events ∧ ∀ i, (z'.w.log.Corrupt i ↔ ∃ k ∈ F i, k < n + l.length) ∧ (z.w.log.Corrupt i → z'.w.state i = z.w.state i) ∧ (l ≠ [] → F i = some n → z'.w.state i = z.held i)
  | [], _, _, _, _, h, _, _, f => ⟨[], _, rfl, (List.append_nil _).symm ▸ h, List.suffix_refl _, fun i => ⟨f i, fun _ => rfl, fun u => (u rfl).elim⟩⟩
  | x :: l, n, c, z, w, h, ac, tr, f => by
    have up (i) (e : F i = some n) : ¬ z.w.log.Corrupt i := fun v => by obtain ⟨k, a, b⟩ := (f i).1 v; cases e.symm.trans a; omega
    obtain ⟨z₁, r₁, fl⟩ := runs_falls (o := lifted A A') (F · = some n) id injective_id z h.taken up (const _ ()) ()
    have s₁ := runs_grows r₁
    obtain ⟨y, z₂, r₂, h₂, cm⟩ := (h.fell fl s₁).step ac.1 fun u m => Filed.grows (tr x (.head _) u m) s₁
    have s₂ := runs_grows r₂
    obtain ⟨w', z₃, r₃, h₃, s₃, f₃⟩ := Beside.run l (n := n + 1) h₂ ac.2 (fun x' m u mu => Filed.grows (tr x' (.tail _ m) u mu) (s₁.trans s₂)) fun i => by
      rw [(cm i).1, fl.corrupt, f i]
      exact ⟨fun v => v.elim (fun ⟨k, a, b⟩ => ⟨k, a, by omega⟩) fun v => ⟨_, v.1, by omega⟩,
        fun ⟨k, a, b⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun b => .inl ⟨k, a, b⟩) fun b => .inr ⟨(show k = n from b) ▸ a, i, rfl⟩⟩
    have keep (i) (u : z₁.w.log.Corrupt i) : z₃.w.state i = z.w.state i := ((f₃ i).2.1 ((cm i).1.2 u)).trans (((cm i).2 u).trans (congrFun fl.state i))
    refine ⟨(x.1, y) :: w', z₃, ?_, by rw [told, told_cons, ← List.singleton_append, ← List.append_assoc]; exact h₃, s₁.trans (s₂.trans s₃),
      fun i => ⟨by rw [(f₃ i).1, List.length_cons, Nat.add_right_comm, Nat.add_assoc], fun u => keep i ((fl.corrupt i).2 (.inl u)),
        fun _ e => (keep i ((fl.corrupt i).2 (.inr ⟨e, i, rfl⟩))).trans (h.taken.stands (up i e))⟩⟩
    have r₀ : runs (lifted A A') (falls site kem F n) z = ((), z₁) := (runs_map ..).trans (congrArg (fun y : (Party six → Unit) × Both site kem six => ((), y.2)) r₁)
    rw [List.map_cons, relaying, runs_then _ r₀]
    erw [runs_then _ r₂]
    rw [runs_map, r₃]
theorem relaying_append {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {F} : ∀ (l l' : List _) {n} {z z₁ z₂ : Both T K G} {w w'}, runs o (relaying T K F n l) z = (w, z₁) →
    runs o (relaying T K F (n + l.length) l') z₁ = (w', z₂) → runs o (relaying T K F n (l ++ l')) z = (w ++ w', z₂)
  | [], _, _, _, _, _, _, _, a, b => by cases a; exact b
  | x :: l, l', n, z, z₁, z₂, w, w', a, b => by
    rw [relaying, runs_bind, runs_bind, runs_map] at a
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
    rw [List.cons_append, relaying, runs_bind, runs_bind, runs_map, relaying_append l l' (w' := w') (z₂ := z₂) (Prod.eta _).symm (by rw [Nat.add_right_comm]; exact b)]
    rfl
theorem beside_start : Beside A A' start ⟨fun _ => none, opening site kem 0 0 seed⟩ [] :=
  ⟨fun _ => nofun, fitted_start A A', fun _ => ⟨nofun, nofun⟩, fun _ => rfl, fun _ _ _ _ _ => nofun, fun _ _ _ _ _ => nofun, fun _ _ _ => rfl, fun _ _ => nofun, fun _ => List.Subset.refl _,
    fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ l _ _ _ _ _ _ e => by cases l <;> cases e⟩
theorem one_stands {C : Finset (Party six)} (b : six.Bears C) {ρ} {S : Finset (Party six)} (sub : S ⊆ six.members ρ) (many : 3 ≤ #S) : ∃ j ∈ S, j ∉ C := by
  by_contra! u
  have : #S ≤ 1 := (card_le_card fun j m => mem_inter.2 ⟨sub m, u j m⟩).trans ((b ρ).trans (show (3 - 1) / 2 ≤ 1 by decide))
  omega
end Carry
/-- The word was heard, and it stands in the record if its machine never fell. -/
def Logged {G : Setup} {T : Site} {K : MoulinMajority.Kem} (w : List (Party G × Said G)) (z : Board T K G) (i : Party G) (t : Task G) (rid : Dig) (n : ℕ) (y : Bytes) : Prop :=
  ∃ u, (i, u) ∈ w ∧ u.mark = some (t, rid, n) ∧ u.word = .octets y ∧ (¬ z.log.Corrupt i → ∃ run x, .step i run x u [] ∈ (asRead z).log.events)
/-- The claim on the run at the setting of its proof, where each move meets Q. -/
def Tested (Q : Sit × (Command (MoulinMajority.Sessions.types Tri Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Making.Bid) → Prop) : Prop := let T := Carry.site; let K := Carry.kem; ∃ (o : Tables six) (x : _) (l : List _) (key key' : MoulinMajority.KeyInfo) (msg msg' : Bytes) (rid : Dig) (σ : Sig) (a a' : ℕ → Vals) (k : ℕ),
  (∀ m ∈ l, ∃ y, Q y ∧ m = Carry.upMove y) ∧ K.fail = 0 ∧ key.committee = 0 ∧ key'.committee = 1 ∧ (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ a 0 = a' 0 ∧ k < l.length ∧
  ∀ F, six.Bears {i | (F i).isSome} → ∃ w z, (w, z) ∈ outcomes o (Prod.fst <$> (relaying T K F 0 l).serve (acting T K) fun _ => none) (opening T K 0 0 x) ∧
    let c := (asRead z).log; let t : Task six := .batch (six.members 1) key'.up 4
    (∃ r, Handover c key.up key'.up r ∧ ∀ i, ∀ n < 5, ∃ y, Heard w i (handed six key.up) r n y) ∧
    (∀ i, z.log.Corrupt i ↔ ∃ n ∈ F i, n < l.length) ∧ (∀ i ∈ six.members 1, F i = some k → ∃ b ∈ (z.state i).2.procs 2, b.proc.t = t ∧ b.proc.live ∧ b.proc.age = 9) ∧
    Budget c ∧ Capped c ∧ ¬ Twice (asRead z) ∧ Stored c key.up ∧ Stored c key'.up ∧ (∀ t' r, Ran c t' r → t' = born six ∨ t' = handed six key.up ∨ t' = t) ∧
    (∀ i ∈ six.members 0 \ fallen z, Keeps (asRead z) i key.up (· = curve 1 a (six.point i))) ∧ (∀ i ∈ six.members 1 \ fallen z, Keeps (asRead z) i key'.up (· = curve 1 a' (six.point i))) ∧
    (∃ w₂ w₆, (∀ i ∈ six.members 1, Logged w z i t rid 20 (w₂ i) ∧ Logged w z i t rid 24 (w₆ i)) ∧
      fixed (fun y => o (.inl y)) (MoulinMajority.Sealed.OnBytes.Moves.Making.finish (G := six.static ∅) (.batch (six.members 1) key' 4) key' msg w₂ w₆) = .pure (some σ)) ∧
    Excused c key.up msg ∧ fixed o ((onBytes T K six).verify z.log.pub (key.rho, high key.t) msg σ) = .pure True ∧ fixed o (judge T K forged (key'.up, msg', σ) z) = .pure True
theorem Carry.tested {Q} (h₀ : ∃ T T' l₁ l₂ l₃ key key' σ α α' c, (∀ x ∈ l₁ ++ l₂ ++ l₃, Q x) ∧ Whole (low T T') l₁ l₂ l₃ key key' σ α α' c) : Tested Q := by
  obtain ⟨A, A', l₁, l₂, l₃, key, key', σ, α, α', c, q, W⟩ := h₀
  obtain ⟨home, rfl, zero⟩ := W.same
  set key' : MoulinMajority.KeyInfo := { key with runNo := 1, committee := 1 } with hk
  have pos : 0 < l₃.length := List.length_pos_iff.2 W.mid.1
  refine ⟨lifted A A', seed, (l₁ ++ l₂ ++ l₃).map upMove, key, key', [], [0], MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.two, σ, α, α', (l₁ ++ l₂).length, fun m u => let ⟨y, a, b⟩ := List.mem_map.1 u; ⟨y, q y a, b.symm⟩,
    by unfold Carry.kem; exact MoulinMajority.ByteMove.Wit.plain_fail, home, rfl, rfl, zero, by rw [List.length_map, List.length_append (as := l₁ ++ l₂)]; omega, fun F bears => ?_⟩
  have few {z : Board site kem six} {n} (f : ∀ i, z.log.Corrupt i ↔ ∃ k ∈ F i, k < n) : six.Bears (fallen z) := fun ρ =>
    (card_le_card (inter_subset_inter_left fun j m => by obtain ⟨k, a, -⟩ := (f j).1 (mem_fallen.1 m); simp [Option.mem_def.1 a])).trans (bears ρ)
  obtain ⟨a₁₂, a₃⟩ := accepts_append.1 W.accepts
  obtain ⟨a₁, a₂⟩ := accepts_append.1 a₁₂
  obtain ⟨w₁, z₁, r₁, h₁, -, f₁⟩ := Beside.run (F := F) l₁ (n := 0) beside_start a₁ (fun x m => by rw [W.first x m]; nofun) fun _ => ⟨nofun, nofun⟩
  have filed : Filed z₁.w (zeros 64) key.up := by
    obtain ⟨j, mj, sj⟩ := one_stands (few fun i => (f₁ i).1) (ρ := 0) subset_rfl (by decide)
    obtain ⟨y, m⟩ := W.made j mj
    exact h₁.filed j (mem_fallen.not.1 sj) _ (by rw [h₁.held]; exact List.mem_map.2 ⟨_, m, rfl⟩)
  obtain ⟨w₂, z₂, r₂, h₂, s₂, f₂⟩ := Beside.run (F := F) l₂ h₁ a₂ (fun x m u mu => W.later x (List.mem_append_left _ m) u mu ▸ filed) fun i => (f₁ i).1
  have hand : Handover (asRead z₂.w).log key.up key'.up one := by
    obtain ⟨⟨la, lb, rfl, op, st⟩, -⟩ := W.moved
    obtain ⟨aa, ab⟩ := accepts_append.1 a₂
    have tr (x) (m : x ∈ la ++ lb) := W.later x (List.mem_append_left _ m)
    obtain ⟨wa, za, ra, ha, sa, fa⟩ := Beside.run (F := F) la h₁ aa (fun x m u mu => tr x (List.mem_append_left _ m) u mu ▸ filed) fun i => (f₁ i).1
    obtain ⟨wb, zb, rb, -, sb, -⟩ := Beside.run (F := F) lb ha ab (fun x m u mu => tr x (List.mem_append_right _ m) u mu ▸ Filed.grows filed sa) fun i => (fa i).1
    obtain rfl : zb = z₂ := (Prod.mk.inj ((relaying_append _ _ ra (by rw [List.length_map]; exact rb)).symm.trans (List.map_append ▸ r₂))).2
    rw [told, ← told_append] at ha
    obtain ⟨j, mj, sj⟩ := one_stands (few fun i => (fa i).1) (ρ := 1) subset_rfl (by decide)
    obtain ⟨y, m⟩ := st j mj
    obtain ⟨_, _, _, _, _, a, b, -⟩ := ha.filed j (mem_fallen.not.1 sj) _ (by rw [ha.held]; exact List.mem_map.2 ⟨_, m, rfl⟩)
    exact (Gate.handover (key' := key'.up) (ha.gate _ _ op) (by rw [show code one = 1 from code_one]; rfl) ⟨_, _, _, _, _, read_step.2 ⟨_, a, rfl⟩, b⟩).grows sb
  rw [told, ← told_append] at h₂
  obtain ⟨w₃, z, r₃, h, s₃, f⟩ := Beside.run (F := F) l₃ h₂ a₃ (fun x m u mu => W.later x (List.mem_append_right _ m) u mu ▸ Filed.grows filed s₂) fun i => (f₂ i).1
  rw [told, ← told_append, ← W.ends] at h
  have r : runs (lifted A A') (relaying site kem F 0 ((l₁ ++ l₂ ++ l₃).map upMove)) ⟨fun _ => none, opening site kem 0 0 seed⟩ = (w₁ ++ w₂ ++ w₃, z) := by
    rw [List.map_append, List.map_append]
    exact relaying_append _ _ (relaying_append _ _ r₁ (by rw [List.length_map]; exact r₂)) (by rw [List.length_append, List.length_map, List.length_map, ← Nat.add_assoc]; exact r₃)
  have bear := few fun i => (f i).1
  obtain ⟨j₀, m₀, u₀⟩ := one_stands bear (ρ := 0) subset_rfl (by decide)
  obtain ⟨j₁, m₁, u₁⟩ := one_stands bear (ρ := 1) subset_rfl (by decide)
  have source {i run x y n} (m : .step i run x y n ∈ (asRead z.w).log.events) : ∃ x₀ y₀ n₀, .step i run x₀ y₀ n₀ ∈ c.log.events ∧ y = upSaid y₀ ∧
      x = (Same.upBidden (G := six) (C := ∅) x₀).map id fun _ => Order.copy 0 0 := by
    obtain ⟨_, m', rfl⟩ := read_step.1 m
    obtain ⟨_, _, _, m₀, rfl, rfl⟩ := h.back _ _ _ _ _ m'
    exact ⟨_, _, _, m₀, rfl, rfl⟩
  have ran' {t r} (v : Ran (asRead z.w).log t r) : t = born six ∧ r = 0 ∨ t = handed six key.up ∧ r = MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.one ∨
      t = .batch (six.members 1) key'.up 4 ∧ r = MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.two := by
    obtain ⟨_, _, _, _, _, _, m, e⟩ := v
    obtain ⟨_, y₀, _, m', rfl, -⟩ := source m
    obtain ⟨⟨t₀, r₀, k⟩, e₀, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    rcases (W.marks _ _ _ _ _ m').2 _ e₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)]
  have good {j} (u : j ∉ fallen z.w) (r) : Good (asRead z.w).log j r := ⟨read_bad.not.2 (mem_fallen.not.1 u), h.line j r (mem_fallen.not.1 u) ▸ W.line j r⟩
  have bu : Budget (asRead z.w).log := ⟨read_fallen z.w ▸ bear, fun t r v => by
    rcases ran' v with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨j₀, mem_union_left _ m₀, good u₀ r⟩, ⟨j₀, mem_union_left _ m₀, good u₀ r⟩, ⟨j₁, m₁, good u₁ r⟩]⟩
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have ca : Capped (asRead z.w).log := ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran' v).elim (·.2) (·.elim (nomatch ·.1) (nomatch ·.1)),
    one' _ _ fun y ⟨_, _, _, v⟩ => (ran' v).elim (nomatch ·.1) (·.elim (·.2) (nomatch ·.1))⟩, fed_read _, h.trusted⟩
  have holds {j} (u : j ∉ fallen z.w) {k v κ} (m : (zeros 64, k, v, κ) ∈ (c.state j).1.1.2.named) : Stored (asRead z.w).log k.up ∧ Keeps (asRead z.w) j k.up (· = v) := by
    have m' : (zeros 64, Same.upRecord (G := six) (C := ∅) whole (k, v, κ)) ∈ (z.held j).2.named := by rw [h.held]; exact List.mem_map.2 ⟨_, m, rfl⟩
    obtain ⟨_, _, _, _, _, a, b, -⟩ := h.filed j (mem_fallen.not.1 u) _ m'
    exact ⟨⟨_, _, _, _, _, read_step.2 ⟨_, a, rfl⟩, b⟩, read_bad.not.2 (mem_fallen.not.1 u), _,
      List.mem_map.2 ⟨_, (h.taken.stands (mem_fallen.not.1 u) ▸ m' : _ ∈ (z.w.state j).2.named), rfl⟩, rfl, rfl⟩
  have st₀ := (holds u₀ (W.old j₀ m₀).choose_spec).1
  have st₁ := (holds u₁ (W.fresh j₁ m₁).choose_spec).1
  have ask : upRequest (G := six) (C := ∅) (asked key') = ⟨holding six Unit (formOf (gear kem six)).level [key'.up] key'.up, six.members 1, [], .attempts [0]⟩ :=
    congrArg (Request.mk · _ _ _) (up_holding (G := six) (C := ∅) (Same.gears_match (G := six) (C := ∅) kem).form.level [key'] key').symm
  have val (msg) : fixed (lifted A A') ((onBytes site kem six).verify z.w.log.pub (key.rho, high key.t) msg σ) = .pure True := by
    show fixed _ (Prog.via _ (Prog.via _ _)) = _
    rw [Common.via_via, MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.fixed_through _ fineTable _ fun _ => rfl]
    exact W.valid msg
  obtain ⟨v₂, v₆, sp, fin⟩ := W.spoke
  have heard {i n y} (s : MoulinMajority.Sealed.OnBytes.Moves.Making.Spoke (seen c) i (tB key') MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.two n y) :
      Logged (w₁ ++ w₂ ++ w₃) z.w i (.batch (six.members 1) key'.up 4) MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.two n y := by
    obtain ⟨_, _, u, _, m, a, b⟩ := s
    obtain ⟨_, m, -⟩ := seen_mem.1 m
    exact ⟨upSaid u, (h.forth _ _ _ _ _ m).1, congrArg (Option.map _) a, congrArg (MoulinMajority.Sealed.OnBytes.Word.up (G := six) (C := ∅)) b,
      fun v => ⟨_, _, read_step.2 ⟨_, (h.forth _ _ _ _ _ m).2 v, rfl⟩⟩⟩
  have no : ¬ Excused (asRead z.w).log key'.up [0] := fun ⟨k, S, ts, _, _, sub, many, did⟩ => by
    obtain ⟨j, mj, uj⟩ := one_stands bear sub many
    obtain ⟨i, -, run, _, _, m⟩ := did j mj (read_bad.not.2 (mem_fallen.not.1 uj))
    obtain ⟨x₀, _, _, m, -, e⟩ := source m
    cases x₀
    swap; · cases e
    rw [(W.marks _ _ _ _ _ m).1 _ rfl] at e
    have := congrArg (fun x : Command (types six Unit) ⊕ Order six => match x with | .inl (.sign r) => r.msg | _ => []) e
    cases this
  refine ⟨w₁ ++ w₂ ++ w₃, z.w, mem_of_ran _ ((ran_map ..).trans (congrArg (fun y : List (Party six × Said six) × Both site kem six => (y.1, y.2.w)) r)),
    ⟨one, hand.grows s₃, fun i n lt => by
      obtain ⟨_, _, u, _, y, m, a, b⟩ := W.moved.2 i n lt
      obtain ⟨_, m, -⟩ := seen_mem.1 m
      exact ⟨y, upSaid u, (h.forth _ _ _ _ _ m).1, congrArg (Option.map _) a, congrArg (MoulinMajority.Sealed.OnBytes.Word.up (G := six) (C := ∅)) b⟩⟩,
    fun i => by rw [(f i).1, List.length_map, List.length_append, List.length_append, Nat.zero_add], fun i m e => ?_, bu, ca, fun ⟨i, a, ma, b, mb, _, ne⟩ => ne ?_, st₀, st₁,
    fun t r v => (ran' v).imp (·.1) (·.imp (·.1) (·.1)), fun i m => (holds (mem_sdiff.1 m).2 (W.old i (mem_sdiff.1 m).1).choose_spec).2,
    fun i m => (holds (mem_sdiff.1 m).2 (W.fresh i (mem_sdiff.1 m).1).choose_spec).2, ⟨v₂, v₆, fun i m => ⟨heard (sp i m).1, heard (sp i m).2⟩, fin⟩,
    ⟨key'.up, six.members 1, [0], st₁, rfl, subset_rfl, (by decide : 3 ≤ #(six.members 1)), fun j m u => ?_⟩, val _, ?_⟩
  · obtain ⟨a, ea, e₁, e₂, e₃⟩ := W.mid.2 i m
    rw [(f i).2.2 W.mid.1 (by rw [e, List.length_append, Nat.zero_add]), h₂.held]
    exact ⟨_, congrArg (Option.map _) ea, congrArg (MoulinMajority.Task.up (G := six) (C := ∅)) e₁, e₂, e₃⟩
  · exact (W.clear.made i a (h.held i ▸ h.made i ma : a ∈ (up (c.state i)).1.2.made)).trans (W.clear.made i b (h.held i ▸ h.made i mb : b ∈ (up (c.state i)).1.2.made)).symm
  · obtain ⟨y, n, v⟩ := W.approved j m
    exact ⟨j, rfl, 0, _, _, read_step.2 ⟨_, (h.forth _ _ _ _ _ v).2 (read_bad.not.1 u), by rw [← ask]; rfl⟩⟩
  · show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
    rw [Hop.via_bind, Hop.fixed_bind]
    erw [val [0]]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, st₁, no, bu, ca⟩)
theorem signsAfterMove : SignsAfterMove := by
  obtain ⟨o, x, l, key, key', msg, msg', rid, σ, a, a', k, -, f₀, f₁, f₂, f₃, f₄, f₅, run⟩ := Carry.tested (Q := fun _ => True)
    (whole_fits (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ => trivial)
  refine ⟨_, _, o, x, l, key, key', msg, msg', rid, σ, a, a', k, Carry.six_fit, Carry.site_even, f₀, f₁, f₂, f₃, f₄, f₅, fun F bears => ?_⟩
  obtain ⟨w, z, m, hand, bad, mid, bu, ca, n, s₀, s₁, ran, k₀, k₁, ⟨w₂, w₆, said, fin⟩, rest⟩ := run F bears
  have heard {i t r n y} : Logged w z i t r n y → Heard w i t r n y := fun ⟨u, a, b, c, _⟩ => ⟨u, a, b, c⟩
  exact ⟨w, z, m, hand, bad, mid, bu, ca, n, s₀, s₁, ran, k₀, k₁, ⟨w₂, w₆, fun i u => ⟨heard (said i u).1, heard (said i u).2⟩, fin⟩, rest⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
