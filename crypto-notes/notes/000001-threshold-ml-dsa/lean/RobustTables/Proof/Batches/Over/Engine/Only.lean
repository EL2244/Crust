import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.Runs.Local

/-! # Quiet calls of the batches name no stream, draw no salt, start no run and read no result -/
noncomputable section
namespace RobustTables.Batch.Over.Engine
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog MoulinTables
open MoulinTables.Run (Frame)
open MoulinTables.Run.Local
open RobustTools RobustTools.Extra

theorem zero_bind {Q α β : Type} {R : Q → Type} {o : Q → Bool} {x : Prog Q R α} {f : α → Prog Q R β} (hx : x.Calls o 0) (hf : ∀ a, (f a).Calls o 0) :
    (x >>= f).Calls o 0 := Calls.bind_le hx hf le_rfl
/-- A program with no marked call, whose other calls are answered by code with no marked call. -/
theorem via_zero {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {x : Prog Q R α} (hx : x.Calls o 0)
    {k : (c : Q) → Prog Q' R' (R c)} (h : ∀ c, o c = false → (k c).Calls o' 0) : (x.via k).Calls o' 0 := by
  induction x with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hx b)
  | ask c f ih => exact zero_bind (h c (by simpa using hx.1)) fun b => ih b (by simpa using hx.2 b)
theorem via_any {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o' : Q' → Bool} (x : Prog Q R α)
    {k : (c : Q) → Prog Q' R' (R c)} (h : ∀ c, (k c).Calls o' 0) : (x.via k).Calls o' 0 := by
  induction x with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask c f ih => exact zero_bind (h c) ih

section Parts
variable {G : Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching)
theorem redraws_calls (y rid T) (s : E.Sim) : (redraws X M y rid T s).Calls isFix 0 := by
  unfold redraws
  refine Calls.ite trivial (zero_bind (spoils_calls ..) fun a => ?_)
  split
  · trivial
  · exact Calls.sample_bind fun _ => trivial
theorem closes_calls (i u) (s : E.Sim) : (closes X M i u s).Calls isFix 0 := by
  unfold closes
  dsimp only
  refine Calls.ite trivial ?_
  cases s.track u.req.prog u.view.rid with
  | none => trivial
  | some T => exact Calls.ite trivial (redraws_calls ..).map
theorem relays_calls (i n) (s : E.Sim) (o) : (relays i n s o).Calls isFix 0 := by
  unfold relays
  split
  · exact Calls.ite (zero_bind (grow_calls _ _ (fun _ _ => Calls.pure _ 0) _).map fun _ => trivial) trivial
  · trivial
  · trivial
theorem takes_calls (s : G.Sim) (i n c e) : (takes X M s i n c e).Calls isFix 0 := by
  unfold takes
  dsimp only
  split
  · refine Calls.ite (zero_bind (advance_calls ..) fun a => ?_) trivial
    split
    · trivial
    · exact Calls.ite (zero_bind (zero_bind (follows_calls ..) fun _ => spoils_calls ..) fun _ => sends_calls ..)
        (zero_bind trivial fun _ => sends_calls ..)
  · trivial

variable {Q τ : Type} {R : Q → Type} {o : Q → Bool}
/-- The parts of a core that quiet calls run make no marked call. -/
structure Mute (o : Q → Bool) (core : E.Core Q R τ) : Prop where
  go : ∀ i n x, (core.go i n x).Calls o 0
  reply : ∀ i n e x, (core.reply i n e x).Calls o 0
  entry : ∀ m i n b u x, (core.entry m i n b u x).Calls o 0
  finish : ∀ i n x, (core.finish i n x).Calls o 0
  shows : ∀ m i n u x, (core.shows m i n u x).Calls o 0
theorem simulator_mute {up : (c : G.Both) → Prog Q R (Both.Ans G c)} (adv : ∀ c, isFix c = false → (up (.inr c)).Calls o 0)
    (give : ∀ i n y, (up (.inl (.give i n y))).Calls o 0) : Mute o (Extra.simulator (E := E) X M up) := by
  have hash (z : G.Hash) : (up (.inr (.hash z))).Calls o 0 := adv _ rfl
  constructor
  · intro i n s
    simp only [Extra.simulator]
    split
    · exact (via_any _ hash).map
    · exact Calls.ite trivial (zero_bind (give ..) fun _ => (via_zero (zero_bind (join_calls ..) fun _ => relays_calls ..) adv).map)
    · trivial
  · intro i n e s
    simp only [Extra.simulator]
    split
    · exact (via_any _ hash).map
    · exact Calls.ite trivial (zero_bind (give ..) fun _ => via_zero (zero_bind (takes_calls ..) fun _ => relays_calls ..) adv)
    · trivial
  · intro m i n b u s
    simp only [Extra.simulator]
    exact Calls.ite (zero_bind (via_zero (closes_calls ..) adv) fun _ => Calls.sample_bind fun _ => trivial)
      (zero_bind trivial fun _ => Calls.sample_bind fun _ => trivial)
  · intro i n s
    simp only [Extra.simulator]
    split
    · exact Calls.ite (via_zero (verdict_calls ..) adv).map trivial
    · trivial
  · intro m i n u s
    simp only [Extra.simulator]
    refine zero_bind ?_ fun _ => Calls.sample_bind fun _ => trivial
    cases s.track u.req.prog u.view.rid with
    | none => trivial
    | some T => exact via_zero (redraws_calls ..) adv
variable {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q R G.Dg} {core : E.Core Q R τ} {strict : Prop}
  (h : ∀ z, (hash z).Calls o 0) (h' : ∀ z, (hash' z).Calls o 0) (k : Mute o core)
include h' k in
theorem commits_calls (m i n b u x) : (commits' X hash' core m i n b u x).Calls o 0 := by
  unfold commits'
  exact Calls.ite (zero_bind (k.entry ..) fun _ => zero_bind (via_any _ fun _ => h' _) fun _ => trivial) trivial
include h' in
theorem latches_calls (m a) : (latches hash' strict m a).Calls o 0 := (via_any _ fun _ => h' _).map
include h' k in
theorem front_calls (z : E.Ask) (hz : match z with | .fix .. | .draw _ | .start .. | .result .. => False | _ => True) (m x) :
    (front X hash hash' core strict (.inr z) (m, x)).Calls o 0 := by
  have run (i n) {k : Course G → Prog Q R (E.Answer × E.Mem × τ)} (hk : ∀ u, (k u).Calls o 0) :
      ((m.runs i n).elim (pure (.refused, m, x)) k).Calls o 0 := by
    cases m.runs i n with
    | none => trivial
    | some u => exact hk u
  cases z with
  | fix | draw | start | result => exact hz.elim
  | root i n ρ => exact run i n fun u => Calls.ite trivial trivial
  | list i n l =>
    exact run i n fun u => Calls.ite (zero_bind (via_any _ fun _ => h' _) fun r => Calls.ite trivial (Calls.ite trivial
      (Calls.ite (latches_calls h' ..).map (zero_bind (latches_calls h' ..) fun _ => zero_bind (k.go ..) fun _ => trivial)))) trivial
  | reply i n e =>
    refine run i n fun u => Calls.ite (Calls.ite trivial (zero_bind (k.reply ..) fun r => ?_)) trivial
    split
    exacts [trivial, trivial, (commits_calls X h' k ..).map]
  | ready i n pre => exact run i n fun u => Calls.ite (zero_bind (latches_calls h' ..) fun r => Calls.ite (k.finish ..).map trivial) trivial
  | «open» i n => exact run i n fun u => Calls.ite (k.shows ..).map trivial
  | pads i n r => exact run i n fun u => Calls.ite trivial trivial
  | entry i n => exact run i n fun u => Calls.ite trivial trivial
end Parts

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C')
/-- The calls of the functionality that a quiet call does not make. -/
def loud : Lower E → Bool
  | .inl (.inl (.give ..)) => false
  | .inl (.inl _) => true
  | .inl (.inr z) => isFix z
  | .inr _ => false
theorem code_calls (z : E.Call) (hz : Quiet z) (m : E.Mem × E.Sim) : (code X z m).Calls loud 0 := by
  have adv (c) (e : isFix c = false) : (up (E := E) (.inr c)).Calls loud 0 := Calls.call_zero (o := loud) (x := .inl (.inr c)) e 0
  rcases z with (z | z) | z
  · exact (adv (.hash z) rfl).map
  · exact (Calls.call_zero rfl 0).map
  · exact front_calls X.profile (fun _ => Calls.call_zero rfl 0) (simulator_mute X.profile matching adv fun _ _ _ => Calls.call_zero rfl 0) z
      (by cases z <;> exact hz) m.1 m.2

end RobustTables.Batch.Over.Engine
