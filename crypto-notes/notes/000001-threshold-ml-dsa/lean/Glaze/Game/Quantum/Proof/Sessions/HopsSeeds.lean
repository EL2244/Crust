import Glaze.Game.Quantum.Proof.Sessions.HopsKeys
/-! # The seeds of sealed sites stay hidden until they are shown -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {Γ : Setting} {U : Finset (Party Γ.ρ)}

abbrev Placed (h : Spot Γ) (a : Site Γ) : Prop := a = site h
abbrev SeedCall (Γ : Setting) := Keyed.Call B32 (Placed (Γ := Γ))
abbrev SeedReply : SeedCall Γ → Type := Keyed.Call.Reply (fun _ => Crop Γ) _
abbrev SeedCell (Γ : Setting) := Keyed.Cell B32 (Spot Γ) (Site Γ)
abbrev SeedAns : SeedCell Γ → Type := Keyed.Cell.Ans fun _ => Crop Γ
/-- Commitments, pads and seeds go to the box, and the other cells are private. -/
def toSeeds : (z : Cel U) → Prog (SeedCall Γ ⊕ Cel U) (Two SeedReply Cel.Ans) z.Ans
  | .sown a sd => call (R := Two SeedReply Cel.Ans) (.inl (.ask sd a))
  | .own h => call (R := Two SeedReply Cel.Ans) (.inl (.eval h (site h) rfl))
  | .seed h => call (R := Two SeedReply Cel.Ans) (.inl (.show h))
  | z => call (R := Two SeedReply Cel.Ans) (.inr z)
def seedEarly : Cel U → Cel U ⊕ SeedCell Γ
  | .sown a sd => .inr (.base sd a) | .seed h => .inr (.name h) | z => .inl z
def seedEarly' : (z : Cel U) → Two Cel.Ans SeedAns (seedEarly z) → z.Ans
  | .sown .., y | .content _, y | .mask .., y | .veil .., y | .seed _, y | .own _, y => y
def seedLate : Cel U → Cel U ⊕ SeedCell Γ
  | .sown a sd => .inr (.base sd a) | .own h => .inr (.own h (site h)) | z => .inl z
def seedLate' : (z : Cel U) → Two Cel.Ans SeedAns (seedLate z) → z.Ans
  | .sown .., y | .content _, y | .mask .., y | .veil .., y | .seed _, y | .own _, y => y
theorem embeds_seedEarly : Embeds Cel.law (laws Cel.law (Keyed.Cell.law fun _ => Common.unif (Crop Γ))) (seedEarly (U := U)) seedEarly' where
  inj := by rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) e <;> simp_all [seedEarly]
  law := by rintro (_ | _ | _ | _ | _ | _) <;> exact PMF.map_id _
theorem embeds_seedLate : Embeds Cel.law (laws Cel.law (Keyed.Cell.law fun _ => Common.unif (Crop Γ))) (seedLate (U := U)) seedLate' where
  inj := by rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) e <;> simp_all [seedLate]
  law := by rintro (_ | _ | _ | _ | _ | _) <;> exact PMF.map_id _
instance (z : SeedCell Γ) : Countable (SeedAns z) := by cases z <;> infer_instance
section
variable {N H X : Type} {Y : X → Type} {may : H → X → Prop} [Fintype N] [Nonempty N]
/-- How the host of the late box answers. -/
structure Lately (k : (c : Keyed.Call N may) → List (H × N) → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (c.Reply Y may × List (H × N))) : Prop where
  ask : ∀ n x l, (∃ h, (h, n) ∈ l ∧ may h x ∧ k (.ask n x) l = .ask (.own h x) fun y => .ret (y, l)) ∨
    (∀ h, (h, n) ∈ l → ¬ may h x) ∧ k (.ask n x) l = .ask (.base n x) fun y => .ret (y, l)
  eval : ∀ h x u l, k (.eval h x u) l = .ask (.own h x) fun y => .ret (y, l)
  tell : ∀ h l, (∃ n, (h, n) ∈ l ∧ k (.show h) l = .ret (n, l)) ∨
    (∀ n, (h, n) ∉ l) ∧ k (.show h) l = .draw (Common.unif N) fun n => .ret (n, l ++ [(h, n)])
theorem late_box (ν : (x : X) → PMF (Y x)) : ∃ k, Lately k ∧ Keyed.late (N := N) may ν = box (Keyed.Cell.law ν) [] k fun _ => True := by
  refine ⟨_, ⟨fun n x l => ?_, fun _ _ _ _ => rfl, fun h l => ?_⟩, rfl⟩
  · cases o : l.find? fun p => p.2 = n ∧ may p.1 x with
    | none => exact .inr ⟨fun h m u => List.find?_eq_none.1 o _ m (by simpa using u), by simp only [o]⟩
    | some p =>
      have m := List.find?_some o
      simp only [decide_eq_true_eq] at m
      exact .inl ⟨p.1, m.1 ▸ List.mem_of_find?_eq_some o, m.2, by simp only [o]⟩
  · cases o : l.find? (·.1 = h) with
    | none => exact .inr ⟨fun n m => List.find?_eq_none.1 o _ m (by simp), by simp only [o]⟩
    | some p =>
      have m := List.find?_some o
      simp only [decide_eq_true_eq] at m
      exact .inl ⟨p.2, m ▸ List.mem_of_find?_eq_some o, by simp only [o]⟩
end
def isSeed : Cel U → Prop | .seed _ => True | _ => False
/-- The list of the box holds the seeds that were shown. -/
def Shown (l : List (Spot Γ × B32)) (u : Set (Site Γ × B32) × Tab (Cel.Ans (U := U))) : Prop :=
  (∀ a sd, (a, sd) ∈ u.1 ↔ ∃ h, (h, sd) ∈ l ∧ a = site h) ∧ ∀ h n, u.2 (.seed h) = some n ↔ (h, n) ∈ l
variable {k : (c : SeedCall Γ) → List (Spot Γ × B32) → Prog (SeedCell Γ) SeedAns (SeedReply c × List (Spot Γ × B32))}
theorem shown_step (late : Lately k) (g : (z : Cel U ⊕ SeedCell Γ) → Two Cel.Ans SeedAns z) (z : Cel U) (l u) (r : Shown l u) :
    Lock Shown (fixed g ((toSeeds z).serve (Hop.under Cel.Ans k) l))
      (Common.under (half isSeed Cel.law fun z => seedLate' z (g (seedLate z))) showing z u) := by
  obtain ⟨t, T⟩ := u
  rcases z with ⟨a, sd⟩ | x | ⟨key, x⟩ | ⟨h, x⟩ | h | h
  · simp only [toSeeds, serve_call, Hop.under, Common.under, showing, lawWith_map]
    rcases late.ask sd a l with ⟨h, m, rfl, e⟩ | ⟨n, e⟩
    · rw [e, if_pos ((r.1 _ _).2 ⟨h, m, rfl⟩), spot_site, ask, lawWith_call, half_off (c := isSeed) (by exact id), PMF.pure_map, PMF.pure_map]
      exact .pure r
    · rw [e, if_neg fun m => let ⟨h, u⟩ := (r.1 a sd).1 m; n h u.1 u.2, ask, lawWith_call, half_off (c := isSeed) (by exact id), PMF.pure_map, PMF.pure_map]
      exact .pure r
  iterate 3
    simp only [Common.under, showing, lawWith_map, ask, lawWith_call]
    rw [half_off (c := isSeed) (by exact id), PMF.pure_map, PMF.pure_map]
    exact .pure r
  · simp only [toSeeds, serve_call, Hop.under, Common.under, showing, lawWith_map, ask, lawWith_call]
    rcases late.tell h l with ⟨n, m, e⟩ | ⟨n, e⟩
    · rw [e, half_some (c := isSeed) (by trivial) ((r.2 h n).2 m), PMF.pure_map, PMF.pure_map, Set.insert_eq_of_mem ((r.1 _ _).2 ⟨h, m, rfl⟩)]
      exact .pure r
    · rw [e, half_none (c := isSeed) (by trivial) (Option.eq_none_iff_forall_ne_some.2 fun v e => n v ((r.2 h v).1 e)), PMF.map_comp, PMF.map_comp]
      refine Lock.map (Common.unif B32) fun v => ⟨fun a sd => ⟨?_, ?_⟩, fun h' v' => ?_⟩
      · rintro (e | m)
        · cases e; exact ⟨h, List.mem_append_right _ List.mem_cons_self, rfl⟩
        · obtain ⟨h', u⟩ := (r.1 a sd).1 m; exact ⟨h', List.mem_append_left _ u.1, u.2⟩
      · rintro ⟨h', m, rfl⟩
        rcases List.mem_append.1 m with m | m
        · exact .inr ((r.1 _ _).2 ⟨h', m, rfl⟩)
        · cases List.mem_singleton.1 m; exact .inl rfl
      · rw [List.mem_append, List.mem_singleton]
        show update T (.seed h) (some v) (.seed h') = some v' ↔ _
        by_cases u : h' = h
        · subst u
          rw [update_self]; refine ⟨fun e => ?_, fun e => ?_⟩
          · cases e; exact .inr rfl
          · rcases e with e | e
            exacts [(n _ e).elim, by cases e; rfl]
        · rw [update_of_ne fun e => u (Cel.seed.inj e)]; refine (r.2 h' v').trans ?_
          exact ⟨.inl, fun e => e.elim id fun e => (u (Prod.mk.inj e).1).elim⟩
  · simp only [toSeeds, serve_call, Hop.under, late.eval, Common.under, showing, lawWith_map, ask, lawWith_call]
    rw [half_off (c := isSeed) (by exact id), PMF.pure_map, PMF.pure_map]
    exact .pure r
theorem late_le (late : Lately k) (p : On U Bool) : won (laws Cel.law (Keyed.Cell.law fun _ => Common.unif (Crop Γ)))
    (fun z l => (toSeeds z).serve (Hop.under Cel.Ans k) l) (fun _ => True) p [] ≤ won Cel.law showing (fun _ => True) p ∅ :=
  (averages_won _ _ p []).le' ((averages_kept' (ν := Cel.law) isSeed showing (fun _ => True) p ∅).read embeds_seedLate.reads) fun g =>
    val_le_rel (fin := good fun _ => True) (fin' := good fun _ => True) Shown (fun _ _ _ _ => le_rfl) (fun z l u F F' r => shown_step late g z l u r F F') p [] (∅, fun _ => none) ⟨by simp, by simp⟩
theorem forwards_base : Forwards Desk.isAsk Cel.open (still (base (U := U))) := by
  rintro (z | _ | _ | _ | _ | _) s hx <;> try cases hx
  exact .inr ⟨cellOf z, partOf z, open_cellOf z, rfl⟩
theorem seeds_near (U) (D : Caller (Desk.Ans (Γ := Γ))) (v : Gains) (w : ℕ) (b : v.Bounds Desk.isAsk D) (c : Sess.Costs Desk.cost (D ()) w) :
    Near (desk₂ U D) (desk₃ U D) (v.hideX 1 w (1 / 2 ^ 256)) (v.hideE 1 w (1 / 2 ^ 256)) := by
  have := keysApart B32 (Spot Γ) (Site Γ) (fun _ => Crop Γ) Placed (fun _ => Common.unif (Crop Γ)) _ _
    (fun _ _ _ e e' => site_inj (e.symm.trans e')) <|
    bounds_layer (ν₀ := Cel.law) (s := ()) (ok := fun _ => True) (r := toSeeds) (k := (· matches .sown ..)) (forwards_base (U := U)) (by
      rintro (⟨a, sd⟩ | x | ⟨key, x⟩ | _ | _ | _) hz <;> try cases hz
      exacts [⟨.inl (.ask sd a), id, by simp, rfl⟩, ⟨.inr (.content x), id, by simp, rfl⟩, ⟨.inr (.mask key x), id, by simp, rfl⟩])
    (by
      rintro (_ | z | _ | _ | ⟨i, l, ct, n⟩ | _) s hx
      · cases hx rfl
      · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
      · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [still, base]; split_ifs
        exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · trivial)
    (by rintro (_ | _ | _ | _ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) c b
  obtain ⟨k, late, e⟩ := late_box (N := B32) (may := Placed (Γ := Γ)) fun _ => Common.unif (Crop Γ)
  rw [Keyed.early, e, through_still embeds_seedEarly sowing (by rintro (_ | _ | _ | _ | _ | _) <;> rfl) trivial, through,
    rest_still, card_B32] at this
  simp only [Gains.under, max_self, zero_add, one_mul] at this
  refine chains.2.2.1 _ _ _ _ _ _ _ (add_le_add (ENNReal.toReal_mono won_ne_top ((late_le late _).trans_eq ?_)) le_rfl) le_rfl this
  simp only [won, rest, serve_via]; rfl
end Glaze.Game.Quantum.Sessions.Desks
