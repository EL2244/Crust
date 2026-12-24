import Ml87.Glaze.Centred.Proof.Runs.Third
-- A copy of `Glaze.Centred.Proof.Runs.Late` at the constants of ML-DSA-87.
/-! # Honest key generation: rounds 4 and 5, and Load -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
variable {R₀ Qa Qs Qr : ℕ} {K : Crew Γ π} {st : Held₅ π D test own binds} {z : Conf π D test own binds} {g : Fn Γ π} {i : Party Γ.ρ} {b : Base Γ π}
  {ψ : Party Γ.ρ → Pair} {r : Hist π D test own binds} {ops ops' : Party Γ.ρ → Opened₅} {ag : Party Γ.ρ → Party Γ.ρ → B32} {coms : Party Γ.ρ → Dig}

/-! ## The openings -/
/-- The deal whose `u₀` holds the noises `ψ`. -/
def widen (d : Deal Γ.ρ) (ψ : Party Γ.ρ → Pair) : Deal Γ.ρ := ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l, ψ l)⟩
theorem mine_widen (d : Deal Γ.ρ) : mine (widen d ψ) i = mine d i := congrArg (Deal.mk _) (funext fun G => by
  split
  exacts [update_of_ne (ne_empty_of_mem ‹_›) .., rfl])
def Small (u : Pair) : Prop := (∀ k, |centred (modq u.1) k| < 2 ^ 18) ∧ ∀ k, |centred (modq u.2) k| < 2 ^ 18
theorem outcome_ops (s : Sizes Γ.ρ) (y : Party Γ.ρ → B32) : let m := b.made g; let u := (widen m.d ψ).estimate ∅
    outcome m.a.2 (fun i => b.op g i (ψ i) (y i)) =
      if Small u then some (modPair u, image m.a.2 (∑ U, m.d.piece U) - image m.a.2 (centredPair (modPair u))) else none := by
  intro m u
  have a : atZero (fun l => (b.op g l (ψ l) (y l)).2.1) = some (image m.a.2 (∑ U, m.d.piece U)) := atZero_held s m.d m.a.2
  have c : ∑ l, (b.op g l (ψ l) (y l)).1 = modPair u := by
    simp only [Base.op, opening, u, widen, update_self]
    split
    · simp [modPair_zero]
    · rw [sum_add_distrib, sum_signed univ _ fun i l n => by simp only [mem_erase, n, n.symm, Base.later, Base.run]; rw [pair_comm i l]; simp [n, n.symm], add_zero, ← modPair_sum, sum_add_distrib, add_comm,
        ← sum_dealt s]
      exact congrArg (fun x => modPair (x + _)) (sum_congr rfl fun l _ => sum_congr rfl fun U o => if_neg (deals_not_mem (mem_filter.1 o).2))
  simp only [outcome, a, c, Option.bind_eq_bind, Option.bind_some]
  exact if_congr ⟨fun h => h.2, fun h => ⟨fun n l => if_pos n, h⟩⟩ rfl rfl

/-! ## The rounds -/
abbrev Base.com (b : Base Γ π) (g : Fn Γ π) (ops : Party Γ.ρ → Opened₅) (i : Party Γ.ρ) : Dig := val g (.commit (b.sid g) i (ops i))
/-- All parties wait for the round `k`, with the openings `ops` and the list `coms`. -/
structure Waits (g : Fn Γ π) (K : Crew Γ π) (b : Base Γ π) (ops : Party Γ.ρ → Opened₅) (k : ℕ) (coms : Party Γ.ρ → Dig) (st : Held₅ π D test own binds)
    (z : Conf π D test own binds) : Prop where
  calm : Calm K b.cms st z
  blank : ∀ i, Blank (folder st z i)
  run : ∀ i, runOf st z i = (some (b.later g i k (b.com g ops i) coms), ⟨b.coins i, mine (b.made g).d i, ops i⟩)
theorem Three.waits (h : Three g K b ψ r z) (clear : ∀ i, Clear Γ.Δ test (b.made g).d i) :
    ∃ (y : Party Γ.ρ → B32) (ag : Party Γ.ρ → Party Γ.ρ → B32), let ops := fun i => b.op g i (ψ i) (y i)
    Waits g K b ops 4 0 r.2 z ∧ r.1 2 = (fun i => .three (b.com g ops i) (ag i)) ∧ ∀ i, ∀ j ≠ i, ag i j = b.agree g i j := by
  choose y ag said run agree using fun i => (h.third i).2.2 (clear i)
  exact ⟨y, ag, ⟨h.calm, fun i => (h.third i).1, run⟩, funext said, agree⟩
theorem fourth_round (h : Waits g K b ops 4 0 st z) (agree : ∀ i, ∀ j ≠ i, ag i j = b.agree g i j) (place : own → coms = b.com g ops) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (everyone (fun i => .inr (.four coms (ag · i))) st) (z, ()) fun y w =>
      Waits g K b ops 5 coms y.2 w.1 ∧ y.1 = fun i => .four (ops i) := by
  refine (h.calm.later (fun _ => by exact trivial) (fun _ => by exact trivial) h.run h.blank (fun i o r f _ => o = .four (ops i) ∧ Blank f ∧
    r = (some (b.later g i 5 (b.com g ops i) coms), ⟨b.coins i, mine (b.made g).d i, ops i⟩)) fun i bad reg f ld bl => ?_).mono
    fun _ _ c => ⟨⟨c.1, fun i => (c.2 i).2.1, fun i => (c.2 i).2.2⟩, funext fun i => (c.2 i).1⟩
  rw [advance]
  dsimp only
  rw [if_pos (by rfl)]
  refine sat_bind.2 ((sat_others (fun j y => y = ag j i) fun j n => gives_agree.sat ⟨?_, rfl⟩).mono ?_)
  · rw [agree j i n.symm, Base.agree, pair_comm j i]
    exact congrArg (fun s => val g (.agree _ j i _ s)) (commonSum_mine _ (mem_insert_self ..))
  · rintro e _ ⟨a, rfl⟩
    rw [if_pos ⟨fun o => congrFun (place o) i, a⟩]
    exact sat_bind.2 (gives_open.sat (sat_pure.2 ⟨rfl, rfl, bl, rfl⟩))
/-- The record, its name and the matrix, from the messages. -/
def noted (g : Fn Γ π) (cms coins coms : Party Γ.ρ → Dig) (ops : Party Γ.ρ → Opened₅) : Record × Dig × Mat :=
  let sid := val g (.view cms); let s := val g (.toss sid coins); let A := val g (.matrix s.1); let y := (outcome A ops).getD 0
  let x : Record := ⟨sid, val g (.list sid coms), s.2, s.1, y.1, y.2⟩; (x, val g (.id x), A)
theorem gives_oracle {M : Model (scheme₅ π D test own binds)} {x w} : Gives (net (fix g) M) (call (.oracle x)) w (g x) :=
  sat_under.2 (sat_map.2 ((gives_fix g x).sat ⟨rfl, rfl⟩))
theorem gives_recorded {M : Model (scheme₅ π D test own binds)} {cms coins w} : Gives (net (fix g) M) (recorded cms coins coms ops) w (noted g cms coins coms ops) :=
  sat_bind.2 (gives_oracle.sat (sat_bind.2 (gives_oracle.sat (sat_bind.2 (gives_oracle.sat (sat_bind.2 (gives_oracle.sat (sat_bind.2
    (gives_oracle.sat (sat_pure.2 ⟨rfl, rfl⟩))))))))))
/-- Party `i` signed the name `kid` and stored the key with `u₀ = y.1` and `t = y.2`. -/
def Signed (g : Fn Γ π) (K : Crew Γ π) (b : Base Γ π) (kid : Dig) (y : Residue × Common.Vec 8 Fq) (i : Party Γ.ρ) (o : Said₅ π Γ) (f : Folder) (ld : Stored D) : Prop :=
  (∃ σ, o = .five (some σ) ∧ π.checks (K.id i).1 (text kid i) σ) ∧ f.stored kid = some ((b.made g).a, y.2) ∧ f.loaded = ∅ ∧
    ld kid = some (kept D ((b.made g).a, y.2) (shift (mine (b.made g).d i) (centredPair y.1)) fun j => val g (.pair kid {i, j} (b.root g {i, j})))
theorem fifth_round {y} (sure : K.Sure) (h : Waits g K b ops 5 coms st z) (opens : binds → b.com g ops' = coms) (out : outcome (b.made g).a.2 ops' = some y) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (everyone (fun _ => .inr (.five ops')) st) (z, ()) fun a w => Calm K b.cms a.2 w.1 ∧
      ∀ i, Signed g K b (noted g b.cms b.coins coms ops').2.1 y i (a.1 i) (folder a.2 w.1 i) (store a.2 w.1 i) := by
  have e : (noted g b.cms b.coins coms ops').2.1 = val g (.id ⟨b.sid g, val g (.list (b.sid g) coms), (b.made g).salt, (b.made g).a.1, y.1, y.2⟩) := by
    have : (outcome (val g (.matrix (val g (.toss (val g (.view b.cms)) b.coins)).1)) ops').getD 0 = y := (congrArg (·.getD 0) out)
    rw [← this]; rfl
  rw [e]
  refine h.calm.later (x := fun _ => .five ops') (fun _ => trivial) (fun _ => trivial) h.run h.blank (fun i o _ f ld => Signed g K b _ y i o f ld)
    fun i bad reg f ld bl => ?_
  rw [advance]
  dsimp only
  rw [if_pos (by rfl)]
  refine sat_bind.2 ((gives_each (v := b.com g ops') fun _ => gives_hashed).sat ?_)
  rw [if_pos (by exact fun c l => congrFun (opens c) l), show outcome (b.later g i 5 (b.com g ops i) coms).a.2 ops' = some y from out]
  refine sat_bind.2 (gives_hashed.sat (sat_bind.2 (gives_hashed.sat (sat_bind.2 (sat_store (sat_bind.2 (sat_sign fun s m => sat_pure.2 ⟨rfl, ?_⟩)))))))
  obtain ⟨σ, rfl, c⟩ := sure.sign i _ s m
  exact ⟨⟨σ, rfl, c⟩, update_self .., bl.2, update_self ..⟩
/-- The party has no run and no key. -/
def Idle (s : State₅ π D) : Prop := (s.2.1 0).1 = none ∧ Blank s.2.2.1
theorem fifth_fails (h : Waits g K b ops 5 coms st z) (out : outcome (b.made g).a.2 ops' = none) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (everyone (fun _ => .inr (.five ops')) st) (z, ()) fun a w =>
      Calm K b.cms a.2 w.1 ∧ ∀ i, Idle (full a.2 w.1 i) := by
  refine h.calm.later (x := fun _ => .five ops') (fun _ => trivial) (fun _ => trivial) h.run h.blank (fun i _ r f _ => r.1 = none ∧ Blank f)
    fun i bad reg f ld bl => ?_
  rw [advance]
  dsimp only
  rw [if_pos (by rfl)]
  refine sat_bind.2 ((gives_each (v := b.com g ops') fun _ => gives_hashed).sat ?_)
  rw [show outcome (b.later g i 5 (b.com g ops i) coms).a.2 ops' = none from out, ite_self]
  exact sat_pure.2 ⟨rfl, rfl, bl⟩
theorem control_load (kid sigs r f) : control₅ (π := π) i own binds (.inr (.load kid sigs)) r f = op₅ .describe >>= fun keys =>
    (f.stored kid).elim (pure (.quiet, r, f)) fun k => (each _ fun l => op₅ (.crypt (.verify l (keys l).1 (text kid l) (sigs l)))) >>= fun ok =>
      if (∀ l, ok l) ∧ kid ∉ f.loaded then op₅ (.load kid) >>= fun _ => pure (.loaded k.pk, r, { f with loaded := insert kid f.loaded }) else pure (.quiet, r, f) := rfl
theorem load_round {v kid sigs k} (h : Calm K v st z) (valid : ∀ l, π.checks (K.id l).1 (text kid l) (sigs l))
    (stored : ∀ i, (folder st z i).stored kid = some k ∧ (folder st z i).loaded = ∅) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (everyone (fun _ => .inr (.load kid sigs)) st) (z, ()) fun a w =>
      Calm K v a.2 w.1 ∧ ∀ i, kid ∈ (folder a.2 w.1 i).loaded ∧ store a.2 w.1 i = store st z i := by
  refine h.round (x := fun _ => .inr (.load kid sigs)) (fun _ => trivial) (letting_inr (v := v) (x := fun _ => .load kid sigs) fun _ => trivial) _
    (fun i => control_load ..) (fun i _ _ f ld => kid ∈ f.loaded ∧ ld = store st z i) fun i bad reg => ?_
  rw [(stored i).1]
  refine sat_bind.2 ((gives_each (v := fun l => π.checks (K.id l).1 (text kid l) (sigs l)) fun _ => gives_verify).sat ?_)
  rw [if_pos ⟨valid, by simp [(stored i).2]⟩]
  exact sat_bind.2 (gives_load.sat (sat_pure.2 ⟨rfl, Set.mem_insert .., rfl⟩))
/-- A party with no run and no key stays so. -/
theorem idle_round {H : Host Γ π u} {t v} {x : Party Γ.ρ → In₅ π Γ} (plain : ∀ i, Plain v (.inr (x i))) (h : Tied st z ∧ Idle (full st z i)) :
    Sat (net H (model₅ π D test own binds R₀ Qa Qs Qr)) (everyone (fun i => .inr (x i)) st) (z, t) fun a w => Tied a.2 w.1 ∧ Idle (full a.2 w.1 i) := by
  refine (round_via (L := .pure ()) (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun j _ _ s _ => j = i → Idle s) h.1 (letting_inr plain).1
    (letting_inr (w := z.log) plain).2 (fun _ _ _ _ _ _ _ => id) fun j bad w _ => ?_).sat.mono fun _ _ ⟨_, c⟩ => ⟨c.1.tied, c.2.2 i rfl⟩
  by_cases e : j = i
  swap
  · exact (sat_true.mono fun _ _ _ => ⟨trivial, fun c => (e c).elim⟩).via
  subst e
  refine via_turn (Sat.via (S := fun r v => r.2.1 = none ∧ Blank r.2.2) ?_ |>.mono fun _ _ _ c => ⟨trivial, fun _ => by simpa [Idle, after] using c⟩)
  by_cases l : Later (x j)
  · rw [control_later l, h.2.1]
    exact sat_true.bind fun _ _ _ => sat_pure.2 ⟨rfl, h.2.2⟩
  · have := plain j
    revert l this
    cases x j <;> simp only [Later, Plain, not_true, false_imp_iff, imp_true_iff]
    rw [control_load, h.2.2.1]
    exact fun _ _ => sat_true.bind fun _ _ _ => sat_pure.2 h.2

end Glaze.Game.Generated.Runs
