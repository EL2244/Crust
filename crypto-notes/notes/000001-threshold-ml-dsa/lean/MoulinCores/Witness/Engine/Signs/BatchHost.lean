import MoulinCores.Witness.Engine.Signs.BatchTurns

/-! # The calls of a batch beside the host -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Specified (Hashing Streaming Intake)
open SeedEngine.Specified.Witness (typed values parties' answers acts_of Acts fixed_give code_still fixed_of expand_pure)
open SeedEngine.Keyed.Proof (dressed reading_give hashOnly_give has_pair entries_table)
open Frame.Supply (Port Post)

section Engine
variable {G : Setting} [G.Chosen]
/-- Calls that a coordinator does not make in a batch. -/
def foreign : G.Call → Bool | .hash _ | .join .. | .reply .. | .verdict .. => false | _ => true
omit [G.Chosen] in
theorem toAll_calls {β : Type} {P : G.Program} {z : β} {k : (j : G.H) → Prog G.Call (Call.Ans G) β} (h : ∀ j, (k j).Calls foreign 0) :
    (Post.toAll P z k).Calls foreign 0 := .map (.mono (.each (a := 0) fun _ => .ite (h _) trivial) (mul_zero _).le)
omit [G.Chosen] in
theorem post_calls (P : G.Program) (ga wr wrap n y rid mac) : (post P ga wr wrap n y rid mac).Calls foreign 0 := by
  have all {β : Type} {z : β} {k : (j : G.H) → Prog G.Call (Call.Ans G) β} (h : ∀ j, (k j).Calls foreign 0) : (Post.toAll P z k).Calls foreign 0 :=
    toAll_calls h
  have rd (k l g o a) : (rounds P ga wr wrap n y k l g o a).Calls foreign 0 := by
    induction k generalizing l g o a with
    | zero => trivial
    | succ k ih => exact .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => .bind (a := 0) (b := 0) (all fun _ => .call_zero rfl _) fun _ => ih ..
  exact .bind (a := 0) (b := 0) (all fun _ => .call_zero rfl _) fun _ => .bind (a := 0) (b := 0) (rd ..) fun _ =>
    .bind (a := 0) (b := 0) (all fun _ => .call_zero rfl _) fun _ => trivial
variable {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {g : (z : Y.Raw) → Y.Ans z} {val : S.short.Streams} {z : G.H → Y.Beside}
theorem start_law {i x priv y} {s : G.Real} (hx : X.parse x = some y)
    (hf : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i)) (rd : ∀ k c, y.prog.reads k c = none) :
    parties' X I g val z (.start i x priv) s = .pure (some (typed g (.name x), fun v => if v ∈ y.prog.targets ∧ v ≠ i then
      (values g val y.prog).table.join (typed g (.name x)) i v else 0), { s with salt := update s.salt i none, runs := put s.runs i (s.count i) (.joining
        ⟨y, priv, fun _ _ => none, 0, s.store.at (some i), ⟨typed g (.name x), []⟩, 0, fun _ => none⟩) }) := by
  show fixed (answers g val) (Setting.asks X (.start i x priv) s) = _
  obtain ⟨a, ea, ha⟩ := reading_give (values g val) i y.prog (fun u => ∃ v, u = .join (typed g (.name x)) i v) (T := (values g val y.prog).table)
    fun u _ => congrFun (entries_table _) u
  have hj : (fun v => if v ∈ y.prog.targets ∧ v ≠ i then a.join (typed g (.name x)) i v else 0) =
      fun v => if v ∈ y.prog.targets ∧ v ≠ i then (values g val y.prog).table.join (typed g (.name x)) i v else 0 := by
    funext v
    split_ifs with c
    exacts [ha (.join _ i v) (has_pair c.2) ⟨v, rfl⟩, rfl]
  rw [fixed_give]
  simp only [Setting.asks, engine, via_bind, hashOnly_give, hx, if_pos hf, LawfulMonad.bind_assoc, pure_bind, rd, Option.bind_none, Option.map_none, Option.getD_none]
  have ask {β : Type} (k : G.Dg → Prog G.Hash (Hash.Ans G) β) :
      fixed (typed g) (call (R := Hash.Ans G) (Hash.name x) >>= k) = fixed (typed g) (k (typed g (.name x))) := rfl
  rw [ask, ea, pure_bind, via_pure, hj]
  rfl
end Engine

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {B α : Type} {RB : B → Type} {chance pre run}
  {h : (z : K.hash.Raw) → K.hash.Ans z} {val : K.streams.short.Streams} (Z : Hosted K X chance (pre : Prog B RB Unit) run h val)
  {ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB)} {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {s : F.Home ∅ C'} {x : (F.setting ∅ C').Real}
/-- The parties behind the host act as the parties on the table of a program. -/
theorem Hosted.acting {P : (F.setting ∅ C').Program} (hP : P.Shape X.profile) : Acts X.profile K.intake (parties' X.profile K.intake h val Z.beside)
    (fun x => dressed x (values h val P).table (some fun _ => (values h val P).table))
    (fun x => ∃ x', (SeedEngine.Keyed.Proof.Inv X.profile x' ∧ x'.known.isSome) ∧ x = x') P (typed h) :=
  acts_of h val hP Z.beside id id (fun _ => rfl) fun _ _ _ => (PMF.map_id _).symm
theorem Hosted.one (hp : Passing K ps) (hx : SeedEngine.Keyed.Proof.Inv X.profile x ∧ x.known.isSome) {c} (hc : foreign c = false) :
    lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (toPost K c) (s, Z.at' x) =
      (parties' X.profile K.intake h val Z.beside c x).map fun r => (r.1, s, Z.at' r.2) := by
  have e (z : K.Post B) (hz : z.reads = false) : lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (act K (.inr (.engine z))) (s, Z.at' x) =
      (Z.host z.port (Z.at' x)).map fun r => (r.1, s, r.2) := by
    rw [act, askOn, lawWith_call, stepWith_engine, show (portsWith K ps).pass z = _ from hp z hz, lawWith_call]
  have a (c) := Z.acts c x hx
  cases c with
  | hash z =>
    refine (code_still (g := h) (hash := fun w => act K (.inr (.engine (.hash w))))
      (fun w => (e (.hash w) rfl).trans ((congrArg _ (Z.hash w x)).trans (PMF.pure_map ..))) _).trans ?_
    rw [fixed_of (expand_pure h z), PMF.pure_map]
    exact (PMF.pure_map (fun r : _ × (F.setting ∅ C').Real => (r.1, s, Z.at' r.2)) (typed h z, x)).symm
  | join j n y en =>
    exact (e (.join j n y) rfl).trans ((congrArg _ ((lawWith_call ..).symm.trans (a (.join j n y fun _ => ())))).trans (PMF.map_comp ..))
  | reply j n y en => exact (e (.reply j n y) rfl).trans ((congrArg _ ((lawWith_call ..).symm.trans (a (.reply j n y ())))).trans (PMF.map_comp ..))
  | verdict j n y => exact (e (.verdict j n y) rfl).trans ((congrArg _ ((lawWith_call ..).symm.trans (a (.verdict j n y)))).trans (PMF.map_comp ..))
  | _ => cases hc
theorem Hosted.posting (hp : Passing K ps) {P : (F.setting ∅ C').Program} (hP : P.Shape X.profile) {q : Prog (F.setting ∅ C').Call (Call.Ans _) α}
    (hq : q.Calls foreign 0) (hx : SeedEngine.Keyed.Proof.Inv X.profile x ∧ x.known.isSome) :
    ∀ r ∈ (lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (q.via (toPost K)) (s, Z.at' x)).support,
      ∃ r' ∈ (lawWith (parties' X.profile K.intake h val Z.beside) q x).support, r = (r'.1, s, Z.at' r'.2) := by
  induction q generalizing x with
  | ret a => intro r hr; exact ⟨(a, x), mem_lawWith_pure.2 rfl, mem_lawWith_pure.1 hr⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', a, e⟩ := ih b (hq b) hx r hr
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, a⟩, e⟩
  | ask c k ih =>
    intro r hr
    have hc : foreign c = false := by simpa using hq.1
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith _ (toPost K c >>= fun b => (k b).via (toPost K)) _).support from hr)
    rw [Z.one hp hx hc, PMF.mem_support_map_iff] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨x', hx', e⟩ := (Z.acting hP).keep c x ⟨x, hx, rfl⟩ y hy
    obtain ⟨r', a, e'⟩ := ih y.1 (by simpa using hq.2 y.1) (e ▸ hx') r hr
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, a⟩, e'⟩

end MoulinCores.Run.Signs
