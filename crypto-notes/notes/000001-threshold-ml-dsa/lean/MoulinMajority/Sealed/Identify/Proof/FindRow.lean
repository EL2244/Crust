import MoulinMajority.Sealed.Identify.Proof.FindRowBox
import MoulinMajority.Sessions.Proof.Bound
/-! # The rows of the audit: counts, gains and the bound -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (Upto)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

def wd : Want G → Bool := (· matches .pub (.dither ..))
def od : Oracle G → Bool := (· matches .inr (.dither ..))
theorem zero_mapM {Q A : Type} {R : Q → Type} {c : Q → Bool} {f : A → Prog Q R α} (h : ∀ j, Upto c (f j) 0) (l : List A) : Upto c (l.mapM f) 0 :=
  Upto.mapM h l
theorem free {x : Want G} (h : wd x = false := by rfl) : Upto wd (want x) 0 := ⟨by simp [h], fun _ => trivial⟩
theorem free' {x : Point G} (h : od (.inr x) = false := by rfl) : Upto od (at' x) 0 := ⟨by simp [h], fun _ => trivial⟩
theorem inner_free (a : Proc G) (i l c old new k x) : Upto wd (a.inner i D l c old new k x) 0 := (Upto.any _).via fun z => by
  rcases z with z | ⟨_, j, _ | _⟩ | _ | _
  exacts [free, .then free fun _ => free, .then free fun _ => free, free, free]
theorem either {Q : Type} {R : Q → Type} {c : Q → Bool} {b : Prop} {_ : Decidable b} {p q : Prog Q R α} {n} (h : Upto c p n) (h' : Upto c q n) :
    Upto c (if b then p else q) n := by split_ifs <;> assumption
theorem coins_le (a : Proc G) (i salt) : Upto wd (a.coins i salt) 64 :=
  either (.then free fun _ => .map _ (Upto.each (n := 1) fun _ => by first | exact ⟨le_rfl, fun _ => trivial⟩ | exact .map _ ⟨le_rfl, fun _ => trivial⟩)) (.ret _)
theorem reply_le (a : Proc G) (i l r handed tags sum list) : Upto wd (a.reply i D l r handed tags sum list) 64 := by
  unfold Proc.reply
  refine .then free fun _ => either (.ret _) ?_
  dsimp only
  refine either (.then (.ret _) fun _ => ?_) (.then (by cases sum; exacts [.ret _, free]) fun _ => ?_) <;>
  · refine either (.ret _) (.then free fun _ => (coins_le ..).bind (m := 0) fun _ => .then (inner_free ..) fun y => ?_)
    split
    exacts [.then free fun _ => .then free fun _ => .ret _, .ret _, either (.ret _) (.ret _)]
theorem take_le (a : Proc G) (i l armed) (x : Input G V) : Upto wd (a.take i D l armed x) 64 := by
  refine either (.ret _) ?_
  cases x with
  | reply r handed tags sum list => exact either (reply_le ..) (.ret _)
  | _ =>
    simp only [Proc.begin, Proc.handed, Proc.stop, Proc.sign, Proc.online, Proc.drop]
    repeat' first | exact .ret _ | exact free | exact inner_free .. | refine .then ?_ fun _ => ?_ | refine either ?_ ?_ | refine zero_mapM (fun _ => ?_) _ | split
theorem desk_le (d : Desk G V) (i l x) : Upto wd (d.step i D l x) 64 := by
  unfold Desk.step
  split
  · exact .ret _
  · exact .ret _
  · exact either (.map _ (Upto.mono free (Nat.zero_le _))) (.ret _)
  · exact .ret _
  · split
    swap; · exact .ret _
    refine (take_le ..).bind (m := 0) fun y => ?_
    split <;> exact .ret _
theorem real_le (i : Party G) (keys hedge) (x : Want G) : Upto od (x.real i keys hedge) (wd x).toNat := by
  cases x with
  | ora z => exact ⟨le_rfl, fun _ => trivial⟩
  | pub x => cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
  | _ =>
    show Upto od _ 0
    simp only [Want.real]
    repeat' first | exact .ret _ | exact free' | refine .then ?_ fun _ => ?_ | refine .map _ ?_ | refine either ?_ ?_ | refine zero_mapM (fun _ => ?_) _ | refine .each₀ fun _ => ?_
theorem serve_link (bad i) (p : Reading G α) (z : (layered D).Shared) : (onOracles p).serve ((layered D).link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q κ ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x κ ih => exact congrArg (Prog.ask x) (funext ih)
theorem answer_le (x : Threshold.Move (layered D)) (c) (u : ¬ x.isOracle) : Upto od ((model D).answer x c) 64 := by
  cases x with
  | oracle x => exact (u rfl).elim
  | step i run x =>
    refine either (.then ⟨fun _ _ => trivial⟩ fun _ => ?_) (.ret _)
    refine Upto.bind (m := 0) ?_ fun _ => .ret _
    rw [serve_link]
    exact .map _ (.map _ ((desk_le ..).via (real_le _ _ _)))
  | corrupt i => exact .ret _
  | ideal _ x => exact x.elim
theorem setup_le : Upto od (start' D) 0 := .map _ (.then ((Upto.any _).via fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ =>
  .then ⟨fun _ _ => trivial⟩ fun _ => .then ⟨fun _ _ => trivial⟩ fun _ => .ret _)
theorem one_le {f : Dig → Reading G Bind} (h : ∀ u, Upto od (f u) 0) : Upto od (oneToOne f) 0 := by
  unfold oneToOne; generalize Fintype.equivFin Dig = e; revert e; generalize Fintype.card Dig = N
  exact fun e => .map _ (.each₀ fun _ => h _)
theorem binds_le (d : Shown G) : Upto od d.binds 0 := by
  unfold Shown.binds
  refine .map _ (.each₀ fun i => either (.then (zero_mapM (fun _ => ?_) _) fun _ => .then (zero_mapM (fun _ => ?_) _) fun _ => .ret _) (.ret _)) <;>
    exact one_le fun _ => free'
theorem meets_le (d : Shown G) : Upto od d.meets 0 := by
  simp only [Shown.meets]
  repeat' first | exact .ret _ | exact free' | refine .then ?_ fun _ => ?_ | refine .map _ ?_ | refine either ?_ ?_ | refine zero_mapM (fun _ => ?_) _ | refine .each₀ fun _ => ?_
theorem own_le (d : Shown G) (i) : Upto od (d.own i) 64 := by
  refine either (.then ?_ fun _ => Upto.bind (m := 0) (Upto.each (n := 1) fun _ => either ?_ (.ret _)) fun _ => .ret _) (.ret _)
  · repeat' first | exact .ret _ | exact free' | refine .then ?_ fun _ => ?_ | refine .map _ ?_ | refine either ?_ ?_ | refine zero_mapM (fun _ => ?_) _ | refine .each₀ fun _ => ?_
  · first | exact ⟨le_rfl, fun _ => trivial⟩ | exact .map _ ⟨le_rfl, fun _ => trivial⟩
theorem verdict_calls (k y c) : Upto od (verdict (D := D) k y c) (G.n * 64) := by
  refine .map _ ?_
  unfold row entry
  cases List.find? _ y.2.shown with
  | none => exact .ret _
  | some d => exact .then (binds_le d) fun _ => .then (meets_le d) fun _ => Upto.bind (m := 0) (.each (own_le d)) fun _ => .ret _
abbrev asked : Boxed ⊕ Oracle G → Bool := onBelow (· matches .ask _)
theorem route_le (z : Oracle G) : Upto asked (route z) (od z).toNat := by
  rcases z with z | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem salt_gains {dec} {B : Cheaters D} {n k M} {v : Gains} (hv : v.Bounds marked (B.opened dec n)) (hM : Common.Sends marked (B.opened dec n) M) :
    (v.under (max · 1) ((G.n * 64 + 64) * (M + 2))).Bounds (· matches .ask _) ((toSalt D k).run (B.opened dec n)) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toSalt D k) marked _ (max · 1) fun x s u => ?_).1 ⟨(Hop.eval (fun z => (Oracle.law G z).support_nonempty.some) (start' D)).2⟩ _ v _
    ((tools.owns _ _ _ _ _ _ _ _ (toSalt D k) marked _ _ M hM).1 (fun _ => True) _ ⟨fun _ => ?_, fun x s u _ => ?_, fun a s _ => ?_⟩) hv
  · rcases x with (z | _ | _ | _) | x
    any_goals cases u
    refine ⟨route z, ?_, fun k => ?_⟩
    · exact (Common.via_map ..).trans (congrArg _ (bind_pure (route z)))
    · rcases z with z | x
      · exact And.intro (le_max_right ..) fun _ => trivial
      · cases x <;> first | exact And.intro (le_max_right ..) fun _ => trivial | exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
  · exact (setup_le.via route_le).spends (Nat.zero_le _) fun _ _ _ => trivial
  · rcases x with x | x
    · exact ((answer_le x s u).via route_le).spends (Nat.le_add_left ..) fun _ _ _ => trivial
    · have : Upto asked (salting k (.inr x) s) 0 := by
        refine either ⟨le_rfl, fun r => ?_⟩ ⟨fun _ _ => trivial⟩
        cases r; exacts [fun _ _ => trivial, trivial]
      exact this.spends (Nat.zero_le _) fun _ _ _ => trivial
  · exact (((verdict_calls k a s).via route_le).mono (Nat.le_add_right ..)).1
theorem rows_of (walks : Walks) (spread : Spread) (judges : Judges) : Rows := fun G V D dec B n k M c v hG grows hv hM l => by
  have p : (0 : ℝ) ≤ 1 / 2 ^ 512 := by positivity
  have l₁ : 0 + 1 * ((G.n * 64 + 64) * (M + 2)) ≤ c := le_trans (by unfold own; rw [zero_add, one_mul]; exact Nat.mul_le_mul_right _ (by omega)) l
  have r := tools.redraws Dig Dig (Fn G) ((toSalt D k).run (B.opened dec n)) _ 1 _ false p
    (by convert salt_gains (k := k) hv hM using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, Bool.not_false] at r
  obtain ⟨f₁, f₂, -, -⟩ := grows.2.1 _ _ 1 _ l₁ p
  exact (Real.sqrt_le_sqrt (before dec B n k)).trans
    (r.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (afterwards walks spread judges hG dec B n k) f₂)) f₁))
end MoulinMajority.Sealed.Identify.Row
