import MoulinHelped.Sealed.Keys.Stored.Pairs
import MoulinHelped.Sealed.Keys.Witness.AmongRounds
import MoulinHelped.Sealed.Keys.Proof.More
/-! # The first two rounds on changed ciphertexts, and the names of keys in later rounds -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out Batch Phase hear send)
open MoulinHelped.Sealed.Seen (wants needsAt markAt dueAt tagsAt Stand On lookup_zip under_under)
variable {G : Setup} {α β : Type} {W : Wire G} {o : Tables G} {dec : Bytes → Inner G} {s s' : Finset (Party G)} {th th' rid : Dig} {d p : ℕ}
  {c c' : Config (layered W)} {t : Task G} {M : Task G → Dig → Prop}

theorem take_ring (a : Seat G) (i armed x) : Pay (fun _ => 0) (a.take i W armed (.layer x)) 0 fun y => ∀ z ∈ y, z.2.1.ring = a.ring ∧
    ∀ r ∈ z.2.2, r.2.2 = fun j => if j ∈ G.members r.1.committee then a.ring j else none := by
  unfold Seat.take; dsimp only
  refine pay_ite (fun _ => Pay.map _ ((Pay.free _).mono le_rfl fun q _ _ m => ?_)) fun _ => ?_
  · obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨rfl, nofun⟩
  split
  swap; · exact .ret nofun
  refine pay_ite (fun _ => ?_) fun _ => .ret nofun
  unfold Seat.reply Seat.drop
  dsimp only
  repeat' first
    | exact .ret fun _ m => by cases m; exact ⟨rfl, fun r m => by first | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl) | cases m⟩
    | refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => ?_
    | split
/-- A call of an oracle, or a later input for process 0. -/
def mild : Threshold.Move (layered W) → ℕ
  | .oracle _ | .step _ _ (.inr (.give 0 (.layer _))) => 0
  | _ => 1
/-- Process 0 of each machine holds the names κ, and each record holds them within its committee. -/
def Ringed' (κ : Party G → Ring G) (c : Config (layered W)) : Prop := ∀ i, (∀ a ∈ (c.state i).2.procs 0, a.ring = κ i) ∧
  ∀ r ∈ (c.state i).2.records, r.2.2 = fun j => if j ∈ G.members r.1.committee then κ i j else none
theorem ringed_step {κ} {x} (m : mild x ≤ 0) (h : Ringed' κ c) : Pay (fun _ => 0) ((model W).answer x c) 0 fun y => Ringed' κ y.2 := by
  rcases x with z | ⟨i, run, x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨_ | p, z | z⟩⟩ | i | ⟨_, x⟩ <;> try cases m
  · exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  refine pay_ite (fun _ => ?_) fun _ => .ret h
  have desk : Pay (fun _ => 0) ((c.state i).2.step i W (.inr (.give 0 (.layer z)))) 0 fun y => (∀ a ∈ y.2.procs 0, a.ring = κ i) ∧
      ∀ r ∈ y.2.records, r.2.2 = fun j => if j ∈ G.members r.1.committee then κ i j else none := by
    rw [Desk.step]; split
    swap; · exact .ret (h i)
    rename_i a e
    refine Pay.bind (n := 0) (m := 0) (take_ring a i _ z) fun y u => ?_
    rcases y with _ | ⟨y, b', r⟩
    · exact .ret (h i)
    have v := (h i).1 a e
    exact .ret ⟨fun a' m => by simp only [update_self] at m; cases m; exact (u _ rfl).1.trans v,
      fun r' m => (List.mem_append.1 m).elim ((h i).2 r') fun m => v ▸ (u _ rfl).2 r' (Option.mem_toList.1 m)⟩
  have k (v) : Pay (fun _ => 0) ((layered W).step i run (.inr (.give 0 (.layer z))) v (c.state i)) 0 fun y => (∀ a ∈ y.2.2.procs 0, a.ring = κ i) ∧
      ∀ r ∈ y.2.2.records, r.2.2 = fun j => if j ∈ G.members r.1.committee then κ i j else none := Pay.map _ (desk.via fun _ => Pay.free _)
  refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret fun j => ?_
  by_cases e : j = i
  · subst e; simpa only [update_self] using u
  · have := h j
    rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at this
    exact this
theorem ringed_ran {κ} {q : Net W α} {P} (m : Pay mild q 0 P) (h : Ringed' κ c) : Ringed' κ (ran o q c).2 := by
  have all (q : Net W α) (c) (m : Pay mild q 0 P) (h : Ringed' κ c) : Pay (fun _ => 0) (q.serve (model W).answer c) 0 fun y => Ringed' κ y.2 := by
    induction q generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b v => ih b c (m b v) h
    | ask x k ih => exact Pay.bind (n := 0) (m := 0) (ringed_step m.1 h) fun r u => ih r.1 r.2 (by simpa using m.2 r.1) u
  exact (all q c m h).support o _ (Sealed.Seen.eval_mem o _)
theorem mild_each {n} {f : Fin n → Net W α} (h : ∀ j, Pay mild (f j) 0 fun _ => True) : Pay mild (each n f) 0 fun _ => True := (Pay.each h).up (by simp)
theorem mild_round (t sp x) : Pay mild (roundOn W dec 0 t sp x) 0 fun _ => True := by
  have ora (z) : Pay mild (.ask (.oracle z) .ret : Net W _) 0 fun _ => True := ⟨le_rfl, fun _ => trivial⟩
  refine Pay.bind (n := 0) (m := 0) (P := fun z => ∀ i, ∃ y, z.2 i = .layer y) ?_ fun z u => Pay.bind (n := 0) (m := 0) (mild_each fun i => ?_) fun _ _ => .ret trivial
  · refine Pay.bind (n := 0) (m := 0) (mild_each fun i => ?_) fun _ _ => Pay.bind (n := 0) (m := 0) (mild_each fun _ => ora _) fun _ _ =>
      Pay.bind (n := 0) (m := 0) (ora _) fun _ _ => .ret fun _ => ⟨_, rfl⟩
    unfold openIn; split
    exacts [.ret trivial, ⟨le_rfl, fun _ => trivial⟩, .ret trivial]
  · obtain ⟨y, e⟩ := u i
    split_ifs
    · dsimp only; rw [e]; exact ⟨le_rfl, fun _ => trivial⟩
    · exact .ret trivial
theorem mild_rounds (t) : ∀ n x, Pay mild (roundsOn W dec 0 t n x) 0 fun _ => True
  | 0, _ => .ret trivial
  | n + 1, x => Pay.bind (n := 0) (m := 0) (mild_rounds t n x) fun y _ => mild_round t false y

attribute [local irreducible] Plan.party Task.plan
theorem meet_with (φ : Party G → Ct → Ct) (f : Flat o) (h : Tidy M c) (ok : t.Ok) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid) (name : ∀ u, o (.inl (.inr (.hash (.rid t u)))) = rid)
    {T : Table G} (hT : ∀ q a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run rid q))))) a b))) = T a b) {R : Party G → List (KeyInfo × Vals)} {v : Party G → Vals}
    (recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (free : ∀ i q, p ≤ q → (c.state i).2.procs q = none)
    (line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = rid) ∧ (r = rid → k < 0))
    {κ : Party G → Ring G} (hv : ∀ i ∈ everyone t, (c.state i).2.holds i t = some (v i, κ i)) (sym : ∀ i ∈ everyone t, ∀ j ∈ mates i t, i ∈ mates j t ∧ j ∈ everyone t) {x : Party G → Outgoing G (PartyState G)}
    {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (first : ∀ j, ∃ K₀, t.plan.party t j = .send {} K₀ ∧ K₀ {} 0 = .send (x j) (k j)) :
    ∃ x' c', ran o (meetWith W φ p t) c = (x', c') ∧ (∀ i, ∀ a ∈ (c'.state i).2.procs p, i ∈ everyone t ∧
      a.ring = fun j => if j ∈ mates i t then some (if i < j then (t, ct₀, φ i ct₀) else (t, φ i ct₀, ct₀)) else κ i j) ∧ Now o dec p t rid 1 M (fun j m => m = { batch := some (Sealed.Seen.dealt t T j (x j) (k j)) }) v
      (fun j => if j ∈ everyone t then (x j).body ⟨fun i => (T j i, T i j), 0, 0⟩ else {}) (fun _ => ∅) R (fun _ => none) c' x' := by
  choose K₀ e e' using first
  let u (i : Party G) : Dig := wishes o i (.old (κ i) (.nonce (0, 0)))
  let l (i : Party G) := (mates i t).sort (· ≤ ·)
  let a₀ (i : Party G) : Seat G := ⟨{ t := t, source := (0, 0), nonce := u i }, κ i, v i, fun j => (((l i).zip ((l i).map fun _ => ct₀)).lookup j).getD 0⟩
  obtain ⟨c₁, r₁, w₁⟩ := ran_toEach (x := fun _ => .start p t (0, 0)) (y := fun i => { word := .nonce (u i), cts := (l i).map fun _ => ct₀ })
    (d := fun i => { (c.state i).2 with procs := update (c.state i).2.procs p (some (a₀ i)) }) f h.clear fun i hi => by
      simp only [stepAt, Desk.step, hv i hi]
      rw [if_pos ⟨free i p le_rfl, ok, hi⟩, eval_bind, eval_bind, Sealed.Seen.eval_mapM, eval_pure]; rfl
  have t₁ := h.went w₁ (fun _ _ => nofun) fun i _ => ⟨h.armed i, fun _ => .inl⟩
  let y₁ (i : Party G) : Said G := if i ∈ everyone t then { word := .nonce (u i), cts := (l i).map fun _ => ct₀ } else {}
  let u' (i : Party G) : Dig := match (y₁ i).word with | .nonce u => u | _ => 0
  let ct (i j : Party G) : Ct := φ i ((((l j).zip (y₁ j).cts).lookup i).getD 0)
  let list (i : Party G) : Dig := o (.inr (.cts (only (mates i t) (ct i))))
  let th : Dig := o (.inl (.inr (.hash (.view rid {} (only (everyone t) list)))))
  let b (i : Party G) : Seat G := { a₀ i with
    proc := { (a₀ i).proc with rid := rid, th := th, first := th, memory := { batch := some (Sealed.Seen.dealt t T i (x i) (k i)) } }
    ring := fun j => if j ∈ mates i t then some (if i < j then (t, (a₀ i).sent j, ct i j) else (t, ct i j, (a₀ i).sent j)) else κ i j }
  have gr (i) (hi : i ∈ everyone t) : eval (wishes o i) ((a₀ i).take i W [] (.greet u' (ct i) list)) =
      some (.deal ((x i).body ⟨fun j => (T i j, T j i), 0, 0⟩) [] [], b i, none) := by
    obtain ⟨q₁, q₂⟩ := eval_dealt (needsAt (inner o) i (bare G i) rid th th) (T := T) (fun j => ⟨hT _ _ _, hT _ _ _⟩) (e i) (e' i)
    have x₁ : eval (α := Dig) (wishes o i) (old (κ i) (want (.hash (.rid t (only (everyone t) u'))))) = rid := name _
    have x₂ : eval (α := Dig) (wishes o i) (old (κ i) (want (.hash (.view rid {} (only (everyone t) list))))) = th := rfl
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, by cases t <;> simp_all⟩, Seat.greet, eval_bind, if_neg fun w => w.elim (· rfl) (· (by simp only [u', y₁, if_pos hi]; rfl)), eval_bind, x₁,
      eval_bind, x₂, eval_bind, eval_via, needs_eq, eval_pure]
    erw [q₁, q₂]; rfl
  have at₁ (i) (hi : i ∈ everyone t) : (c₁.state i).2.procs p = some (a₀ i) := by rw [w₁.desk, if_pos hi]; exact update_self ..
  let y₂ (i : Party G) : Said G := { word := .deal ((x i).body ⟨fun j => (T i j, T j i), 0, 0⟩) [] [], mark := some (t, rid, 0) }
  obtain ⟨c₂, r₂, w₂⟩ := ran_toEach (x := fun i => .give p (.greet u' (ct i) list)) (y := y₂) f t₁.clear fun i hi => give_at (t₁.armed i) (at₁ i hi) (gr i hi) one_ne_zero
  have rc₁ (i) : (c₁.state i).2.records = (c.state i).2.records := by rw [w₁.desk]; split_ifs <;> rfl
  have ag₁ (i r) : ages c₁.log i r = ages c.log i r := by rw [w₁.ages]; split_ifs <;> rfl
  refine ⟨(th, fun i => if i ∈ everyone t then y₂ i else {}), c₂, ?_, fun i a ma => ?_, t₁.went w₂ (fun i _ m v => by cases v; exact hM) fun i _ => ⟨t₁.armed i, fun z m => .inl (by simpa using m)⟩,
    fun i hi _ => ⟨_, by rw [w₂.desk, if_pos hi]; exact update_self .., ⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, rfl, rfl, rfl⟩, fun j => ?_, fun i => ?_, fun i q hq => ?_,
    went_line (d := 0) w₂ (fun _ _ => rfl) (by simpa only [ag₁] using line), fun i => ⟨by dsimp only; split_ifs <;> rfl, fun hi => by dsimp only; rw [if_pos hi]⟩⟩
  · exact (ran_then o r₁).trans ((ran_then o (ran_each o (v := list) fun i => rfl)).trans ((ran_then o (a := rid) (c' := c₁)
      (by exact congrArg (fun y : Dig => (y, c₁)) (name _))).trans ((ran_then o (a := th) (c' := c₁) rfl).trans ((ran_then o r₂).trans rfl))))
  · by_cases hi : i ∈ everyone t
    swap; · rw [w₂.desk, if_neg hi, w₁.desk, if_neg hi, free i p le_rfl] at ma; cases ma
    rw [w₂.desk, if_pos hi] at ma
    cases (update_self ..).symm.trans ma
    refine .intro hi <| funext fun j => ite_congr rfl (fun m => ?_) fun _ => rfl
    have e₁ : (a₀ i).sent j = ct₀ := congrArg (Option.getD · 0) (lookup_zip (fun _ => ct₀) ((mem_sort _).2 m))
    have e₂ : ct i j = φ i ct₀ := by
      simp only [ct, y₁, if_pos (sym i hi j m).2]; rw [lookup_zip (fun _ => ct₀) ((mem_sort _).2 (sym i hi j m).1)]; rfl
    rw [e₁, e₂]
  · have z : tagsAt (inner o) 0 th (fun _ => ∅) (fun j => if j ∈ everyone t then (x j).body ⟨fun i => (T j i, T i j), 0, 0⟩ else {}) j = 0 := if_neg (notMem_empty _)
    split_ifs with hj v
    exacts [⟨⟨[], [], by simp only [if_pos hj, y₂]⟩, z⟩, (v rfl).elim, ⟨by simp only [if_neg hj], rfl, z⟩]
  · rw [w₂.desk, ← recs, ← rc₁]; split_ifs <;> simp
  · have : (c₁.state i).2.procs q = none := by rw [w₁.desk]; split_ifs; exacts [(update_of_ne hq.ne' ..).trans (free i q hq.le), free i q hq.le]
    rw [w₂.desk]; split_ifs; exacts [(update_of_ne hq.ne' ..).trans this, this]
end MoulinHelped.Sealed.Keys.Seen
