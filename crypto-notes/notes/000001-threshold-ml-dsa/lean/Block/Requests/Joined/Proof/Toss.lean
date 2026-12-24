import Block.Requests.Joined.Proof.Opening
/-! # Toss 1 becomes the trusted coin -/
noncomputable section
set_option maxRecDepth 4096
namespace Block.Listed.Toss
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
open Block.Joined.Toss
open Common Common.Threshold Common.Hop Moulin Classical
open MoulinBlock.Engine (Crs simulator)
open MoulinBlock.Engine.Toss
open scoped ENNReal
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps} {n N : ℕ} {β : Type} {u : Sim Z C R × Low Q Z C R}

abbrev seen (u : Sim Z C R × Low Q Z C R) := u.1.2.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
theorem look_tracks (hu : Good Q n N u) : Tracks (drop2 Q) (fun l v => l = seen u ∧ v = u)
    (tossLaw Q n .look u) (simLaw Q n false .look (drop2 Q u)) := by
  show Tracks _ _ (simLaw Q n true .look u) _
  rw [simLaw_eq, simLaw_eq]
  erw [law_pure, law_pure, PMF.pure_map, PMF.pure_map]
  exact .pure (s := u) ⟨rfl, rfl⟩
theorem join_tracks (hu : Good Q n N u) (i c old) : Tracks (drop2 Q)
    (fun r v => Good Q n N v ∧ v.1 = u.1 ∧ ((∃ y ∈ r.join, .token () ∈ y.2) → c ∈ (prep v.2.1).joined))
    (tossLaw Q n (.base (.inl (.step i c (.inl (.other (.inl (.coin c old))))))) u)
    (simLaw Q n false (.base (.inl (.step i c (.inl (.other (.inl (.coin c old))))))) (drop2 Q u)) := by
  have mild : Mild Q (.base (.inl (.step i c (.inl (.other (.inl (.coin c old))))))) u :=
    ⟨fun _ e => by cases e; trivial, nofun, nofun, nofun⟩
  refine (mild_tracks hu mild).mono fun r hr h => ⟨h, ?_⟩
  change r ∈ (simLaw Q n true _ u).support at hr
  rw [simLaw_eq] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  erw [MoulinBlock.Engine.answer, if_pos rfl] at hy
  obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact ⟨rfl, leaves_of_path answer_join w hw⟩
theorem call_tracks {x : Play Q Z C R} (hu : Good Q n N u) (hx : Mild Q x u) :
    Tracks (drop2 Q) (fun r => Good Q n r.2) (lawWith (tossLaw Q n) ((·, N) <$> call x) u)
      (lawWith (simLaw Q n false) ((·, N) <$> call x) (drop2 Q u)) := by
  erw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  exact (mild_tracks hu hx).map fun _ _ h => ⟨rfl, h⟩
abbrev Fits (q : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (β × ℕ)) (u : Sim Z C R × Low Q Z C R) : Prop :=
  Tracks (drop2 Q) (fun r => Good Q n r.2) (lawWith (tossLaw Q n) q u) (lawWith (simLaw Q n false) q (drop2 Q u))
theorem fits_ite {c : Prop} {_ : Decidable c} {a b : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (β × ℕ)}
    (ha : c → Fits (n := n) a u) (hb : ¬ c → Fits (n := n) b u) : Fits (n := n) (if c then a else b) u := by
  split_ifs with h
  exacts [ha h, hb h]
theorem fits_look (hu : Good Q n N u) {f : _ → Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (β × ℕ)}
    (hf : Fits (n := n) (f (seen u)) u) : Fits (n := n) (call (.look : Play Q Z C R) >>= f) u :=
  (look_tracks hu).bind fun _ _ ⟨e, e'⟩ => e ▸ e' ▸ hf
theorem seen_at {c : ℕ} {a : MoulinBlock.Engine.Run _} (ha : u.1.2.runs[c]? = some a) :
    (seen u)[c]? = some (a.party, a.dg, a.wait.bind (·.1)) := by rw [List.getElem?_map, ha]; rfl
theorem fits_pass {c : ℕ} {v : Entry} (hu : Good Q n N u)
    (h : ∀ a : MoulinBlock.Engine.Run _, u.1.2.runs[c]? = some a → Joined.Toss.Batch a.dg.1 → v.sid = c) :
    Fits (n := n) (β := Option Unit) ((·, N) <$> call (.pass c v : Play Q Z C R)) u :=
  call_tracks hu ⟨nofun, nofun, nofun, fun _ _ a e => by cases e; exact h a⟩
theorem admit_tracks (x : Play Q Z C R) (hu : Good Q n N u) : Fits (n := n) (admit Q x N) u := by
  fun_cases admit Q x N
  · exact .pure hu
  · refine fits_look hu ((join_tracks hu _ _ _).bind fun r v ⟨hv, e, hj⟩ => fits_ite (fun h => ?_) fun _ => .pure hv)
    refine call_tracks hv ⟨nofun, nofun, fun _ _ _ _ => ?_, nofun⟩
    have := hj h
    rw [List.length_map] at this
    rwa [e]
  · refine fits_look hu (fits_ite (fun ⟨y, hy, ho⟩ => fits_ite (fun hN => ?_) fun _ => .pure hu) fun h => ?_)
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hy)
      unfold Fits
      erw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
      exact (opening_tracks hu ha (opens_iff.1 ho).1 (opens_iff.1 ho).2 hN).map fun _ _ h => ⟨rfl, h⟩
    · refine call_tracks hu ⟨nofun, fun _ _ _ _ a e ha hB h0 => ?_, nofun, nofun⟩
      obtain ⟨rfl, -⟩ := MoulinBlock.Engine.Move.reply.inj e
      exact h ⟨_, seen_at ha, opens_iff.2 ⟨hB, h0⟩⟩
  · refine fits_look hu (fits_pass hu fun a ha ⟨_, _, _, _, hb⟩ => ?_)
    rw [if_pos ⟨_, seen_at ha, by rw [hb]⟩]
  · rename_i h1 h2 h3 h4
    rw [show admit Q x N = (·, N) <$> call x by rw [admit] <;> assumption]
    refine call_tracks hu ⟨fun y e => ?_, fun c r held off _ e => (h3 c r held off e).elim, fun j t e hb => ?_,
      fun c v _ e => (h4 c v e).elim⟩
    · rcases y with _ | _ | _ | ⟨c, (_ | _ | _ | sid) | _⟩ <;> first | trivial | exact (h1 c sid e).elim
    · obtain ⟨k⟩ := t
      obtain ⟨_, _, _, _, rfl⟩ : ∃ P h o K, k = .batch P h o K := hb
      exact (h2 _ _ _ _ _ e).elim

/-- The value of a layer around the adversary under the rules. -/
theorem value_eq (L : Layer _ (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ') _ (face Q Z C R).R (Forgery τ'))
    (b : Bool) (A : Attacker Q Z C R) : ENNReal.ofReal ((drawn Q b Z C R).ideal.chance (L.run A)) =
      val (low Q b) (fun a t => lazy IdealSigner.Oracle.law ((drawn Q b Z C R).last a t.1) t.2 true)
        (L.run A ((), fun i => if i ∈ C then some (.init, fun _ => none) else none))
        (((⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, 0), .init _⟩, fun _ _ => False), []), fun _ => none) := by
  rw [valued]
  erw [raise_lower, avg_pure]
  congr 1
  · funext x t; exact congrArg (fun q => (lazyT _ q t.2).map _) (raise_lower _)
attribute [local irreducible] MoulinBlock.Engine.crs MoulinBlock.Engine.trapdoor admit low MoulinBlock.Engine.answer
theorem law_run (b : Bool) (host) (A : Attacker Q Z C R) (i) (t : Low Q Z C R) :
    lawWith (low Q b) (Layer.run { simulator (α := Forgery τ') (rules n) with host := host } (admitted A) i) t =
      (law (low Q b) MoulinBlock.Engine.crs t).bind fun s => (law (low Q b) MoulinBlock.Engine.trapdoor s.2).bind fun π =>
        (lawWith (under (under (side (low Q b)) host) (admit Q)) (A (i, s.1.withTrapdoor π.1))
          (0, ((s.1.withTrapdoor π.1, π.1), .empty), π.2)).map fun r => (r.1, r.2.2.2) := by
  refine (lawWith_aside (F := face Q Z C R) _ _ _ _).trans ((lawWith_seq _ _ _ _).trans ?_)
  refine (bind_left ((law_inIdeal (F := face Q Z C R) _ _ _).trans (law_bind _ _ _ _)) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun s => ?_)))
  refine (bind_left (law_bind _ _ _ _) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun π => ?_)))
  refine (PMF.pure_bind ..).trans ((lawWith_seq _ _ _ _).trans ?_)
  refine (bind_left (lawWith_serve _ _ _ _) _).trans ((PMF.bind_map ..).trans ?_)
  refine (bind_left ((lawWith_map _ _ _).trans (congrArg (PMF.map _) (lawWith_serve _ _ _ _))) _).trans ?_
  exact (PMF.bind_map ..).trans (PMF.bind_map ..)
theorem run_tracks (A : Attacker Q Z C R) (i) (t : Low Q Z C R) (ht : Kept Q [] ∅ t) : Tracks (drop Q) (fun _ _ => True)
    (lawWith (low Q true) ((tossing Q n).run (admitted A) i) t)
    (lawWith (low Q false) ((simulator (rules n)).run (admitted A) i) (drop Q t)) := by
  have draws {β : Type} {q : MoulinBlock.Engine.Mid (face Q Z C R) β} (hq : Asks (Calm []) q) {t} (ht : Kept Q [] ∅ t) :
      Tracks (drop Q) (fun _ => Kept Q [] ∅) (law (low Q true) q t) (law (low Q false) q (drop Q t)) :=
    law_abs (drop Q) (low_tracks Q) hq ht
  rw [show lawWith (low Q true) ((tossing Q n).run (admitted A) i) t = _ from law_run true (tossing Q n).host A i t,
    show lawWith (low Q false) ((simulator (rules n)).run (admitted A) i) (drop Q t) = _ from
      law_run false (simulator (rules n)).host A i (drop Q t)]
  refine (draws asks_crs ht).bind fun s t ht => (draws asks_trapdoor ht).bind fun π t ht => ?_
  exact (Tracks.lawWith (abs := fun v : ℕ × Sim Z C R × Low Q Z C R => (v.1, drop2 Q v.2)) (K := fun v => Good Q n v.1 v.2)
    (fun x v hv => (admit_tracks x hv).map fun _ _ h => ⟨rfl, h⟩) _
    (s := (0, ((s.withTrapdoor π, π), .empty), t)) ⟨ht.1 ▸ Inv.empty, congrArg _ ht.1, nofun⟩).map fun _ _ _ => ⟨rfl, trivial⟩
end Toss
open Common Common.Hop Toss Block.Joined in
theorem tosses : Tosses := fun Q Z C R n A => by
  refine (ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg)).1 (le_of_eq ?_)
  refine (value_eq (MoulinBlock.Engine.simulator (rules n)) false (admitted A)).trans
    (Eq.trans (Eq.symm ?_) (value_eq (tossing Q n) true (admitted A)).symm)
  have key (i) (t : Low Q Z C R) (ht : Kept Q [] ∅ t) (f : Bool → Threshold.Forgery Requests.τ' → Low Q Z C R → ENNReal)
      (hf : ∀ a t, f true a t = f false a (drop Q t)) : val (low Q true) (f true) ((tossing Q n).run (admitted A) i) t =
      val (low Q false) (f false) ((MoulinBlock.Engine.simulator (rules n)).run (admitted A) i) (drop Q t) := by
    rw [val, val, ← (run_tracks A i t ht).1, avg_map]
    exact congrArg _ (funext fun r => hf _ _)
  exact key _ _ ⟨rfl, Set.empty_subset _⟩ (fun b a t => lazy _ ((drawn Q b Z C R).last a t.1) t.2 true) fun _ _ => rfl
end Block.Listed
