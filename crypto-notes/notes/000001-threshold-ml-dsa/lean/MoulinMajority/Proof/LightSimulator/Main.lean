import MoulinMajority.Proof.LightSimulator.Inv
open MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
open Quantum (Same)
open Common (lawWith_bind lawWith_map)
variable {G : Setup} {σ α β : Type} {g : (x : Call) → σ → PMF (x.Reply × σ)} {Λ : PMF (Tabs G)}

def Joins (V V' : α → GameState G → σ → PMF β) : Prop :=
  ∀ y w z s Λ, Inv w → Fair w Λ → (Λ.bind fun L => V y (retab w L, z) s) = V' y (w, z) s
def thenV (g : (x : Call) → σ → PMF (x.Reply × σ)) (p : OverIdeal ((α × World G) × State G)) (s : σ) (V : α → GameState G → σ → PMF β) : PMF β :=
  (lawWith g p s).bind fun r => V r.1.1.1 (r.1.1.2, r.1.2) r.2
variable {V V' : α → GameState G → σ → PMF β}
theorem thenV_back {p p' : OverIdeal ((α × World G) × State G)} {L} (h : Same p (back L <$> p')) (s) :
    thenV g p s V = (lawWith g p' s).bind fun r => V r.1.1.1 (retab r.1.1.2 L, r.1.2) r.2 := by
  rw [thenV, h, lawWith_map, PMF.bind_map]; rfl
theorem quiet (H : Joins V V') {p : Tabs G → OverIdeal ((α × World G) × State G)} {p'} (h : ∀ L ∈ Λ.support, Same (p L) (back L <$> p'))
    (k : Leaves (fun r => Inv r.1.2 ∧ Fair r.1.2 Λ) p') (s) : (Λ.bind fun L => thenV g (p L) s V) = thenV g p' s V' :=
  (bind_congr_on fun L m => thenV_back (h L m) s).trans ((PMF.bind_comm ..).trans
    (bind_congr_on fun r m => let u := leaves_law g k s r m; H _ _ _ _ _ u.1 u.2))
theorem host_law {μ : Mode G (M G)} (x : Move G) (w z s) (V : x.Reply → GameState G → σ → PMF β) :
    ((lawWith g (MoulinMajority.host μ x (w, z)) s).bind fun r => V r.1.1 r.1.2 r.2) = thenV g ((answer Task.plan μ x w).run z) s V := by
  rw [MoulinMajority.host, lawWith_map, PMF.bind_map]; rfl
variable {w : World G} (hG : G.Ok) (i : Inv w) (f : Fair w Λ)
include hG i f
theorem step_start (j t z s) {V V' : Response G → GameState G → σ → PMF β} (H : Joins V V') :
    (Λ.bind fun L => thenV g ((answer Task.plan (real G) (.start j t) (retab w L)).run z) s V) =
      thenV g ((answer Task.plan (mode ∅) (.start j t) w).run z) s V' := by
  let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
  let W : World G := { w with runs := w.runs ++ [a] }
  by_cases c : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (z.share t j).isSome = true ∧
      (t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
  · have ga : Good w.tables w.runs.length a := ⟨c.1, (mem_sdiff.1 c.2.1).1, nofun, nofun⟩
    have iW : Inv W := fun n x u => by
      rcases lt_or_ge n w.runs.length with q | q
      · exact i n x ((List.getElem?_append_left q).symm.trans u)
      · have v := (List.getElem?_append_right q).symm.trans u
        obtain ⟨p, rfl⟩ := List.getElem?_eq_some_iff.1 v
        obtain rfl : n = w.runs.length := by simp only [List.length_singleton] at p; omega
        simpa using ga
    have e (μ : Mode G (M G)) (L) (u : μ.takes = (real G).takes) : (answer Task.plan μ (.start j t) (retab w L)).run z =
        (World.settle (retab W L) μ w.runs.length a (t.plan.party t j)).run z := by
      simp only [answer, u]
      refine (StateT.run_bind ..).trans ((pure_bind ((z.share t j).isSome, z) _).trans ?_)
      exact congrArg (StateT.run · z) (if_pos c)
    refine quiet H (fun L m => ?_) ?_ s
    · rw [e _ L rfl, show (answer Task.plan (mode ∅) (.start j t) w).run z = _ from e (mode ∅) w.tables rfl]
      exact settle_same (w := W) hG c.1 ga.seat (f.fits L m) iW.seated _ (local_member hG c.1) z
    · rw [show (answer Task.plan (mode ∅) (.start j t) w).run z = _ from e (mode ∅) w.tables rfl]
      refine leaves_mono (fun y ⟨u, b, v, gb⟩ => ⟨iW.set v u gb, f.after u fun n x p q => ⟨x, ?_, q⟩⟩)
        (leaves_settle W ga rfl (local_member hG c.1) z)
      have l := (List.getElem?_eq_some_iff.1 p).1
      rw [v, List.getElem?_set_ne l.ne']
      exact (List.getElem?_append_left l).trans p
  · have e (μ : Mode G (M G)) (L) (u : μ.takes = (real G).takes) : (answer Task.plan μ (.start j t) (retab w L)).run z =
        pure ((.quiet, retab w L), z) := by
      simp only [answer, u]
      refine (StateT.run_bind ..).trans ((pure_bind ((z.share t j).isSome, z) _).trans ?_)
      exact congrArg (StateT.run · z) (if_neg c)
    refine quiet H (fun L m => ?_) ?_ s
    · rw [e _ L rfl, show (answer Task.plan (mode ∅) (.start j t) w).run z = _ from e (mode ∅) w.tables rfl]; exact .refl _
    · rw [show (answer Task.plan (mode ∅) (.start j t) w).run z = _ from e (mode ∅) w.tables rfl]; exact ⟨i, f⟩
theorem step_reply (c r p z s) {V V' : Response G → GameState G → σ → PMF β} (H : Joins V V') :
    (Λ.bind fun L => thenV g ((answer Task.plan (real G) (.reply c r p) (retab w L)).run z) s V) =
      thenV g ((answer Task.plan (mode (w.runs[c]?.elim ∅ fun a => partiesOf a.transcript.task)) (.reply c r p) w).run z) s V' := by
  rcases reply_cases w c r p with ⟨y, l, hl, e⟩ | ⟨a, k, I, ha, ⟨k₀, hk, l, rfl⟩, n, u, e⟩
  · have e' (μ) : answer Task.plan μ (.reply c r p) w = _ := e μ w.tables
    refine quiet H (fun L m => by rw [e, e']; exact .refl _) ?_ s
    rw [e']
    rcases hl with rfl | ⟨a, ha, rfl⟩
    exacts [⟨i, f⟩, ⟨i.set rfl rfl (i c a ha).halt, f.after rfl (after_set rfl fun _ _ _ => rfl)⟩]
  have e' (μ) : answer Task.plan μ (.reply c r p) w = _ := e μ w.tables
  have ga := i c a ha
  have o := ga.flow k₀ hk r l
  have live (b) {w' : World G} (v : w'.runs = w.runs.set c b) : After w w' :=
    after_set v fun x p q => by rw [ha] at p; cases p; rw [q] at hk; cases hk
  rw [ha, e', Option.elim]
  by_cases q : (w.tables.lookup I).isSome
  · rw [if_pos q]
    refine quiet H (fun L m => ?_) (leaves_mono (fun y ⟨x, b, v, gb⟩ => ⟨i.set v x gb, f.after x (live b v)⟩)
      (leaves_rest w ⟨ga.ok, ga.seat⟩ o u (ga.nonce n u) q z)) s
    rw [e, if_pos (((f.fits L m).some I).trans q)]
    exact rest_same hG ga.ok ga.seat (f.fits L m) i.seated c r p o z
  · rw [if_neg q]
    have t : I.1 = a.transcript.task := (rid_task u :)
    have drawn (ν : PMF (Table G)) (F : Table G → M G (Response G × World G)) (V : Response G → GameState G → σ → PMF β) :
        thenV g ((((fun z => (·, z) <$> sample ν : M G _) >>= F : M G _)).run z) s V = ν.bind fun T => thenV g ((F T).run z) s V :=
      PMF.bind_bind ..
    refine Eq.trans (bind_congr_on fun L m => ?_ : _ = Λ.bind fun L => (pairStreams (partiesOf I.1)).bind fun T => (unif (Table G)).bind fun U =>
      thenV g ((rest (real G) c r p a (k₀ r l) (retab w ((I, pick (Both (partiesOf I.1)) T U) :: L))).run z) s V) ?_
    · rw [e, if_neg fun x => q (((f.fits L m).some I).symm.trans x)]
      refine (drawn (unif _) _ V).trans ?_
      rw [← join_law (partiesOf I.1), PMF.bind_bind]
      exact congrArg _ (funext fun T => by rw [join_law, PMF.bind_map]; rfl)
    · refine (PMF.bind_comm ..).trans (Eq.trans ?_ (drawn (pairStreams (partiesOf a.transcript.task)) _ V').symm)
      rw [← t]
      refine congrArg _ (funext fun T => ?_)
      have f' := f.new q T
      have iW : Inv (retab w ((I, T) :: w.tables)) := fun n x v => let y := i n x v
        ⟨y.ok, y.seat, y.flow, fun J h => ⟨(y.named J h).1, (some_iff _ _).2 (.tail _ ((some_iff _ _).1 (y.named J h).2))⟩⟩
      have := quiet (g := g) H (Λ := grown Λ I T) (p := fun L => (rest (real G) c r p a (k₀ r l) (retab w L)).run z)
        (p' := (rest (mode (partiesOf I.1)) c r p a (k₀ r l) (retab w ((I, T) :: w.tables))).run z)
        (fun L m => rest_same (w := retab w ((I, T) :: w.tables)) hG ga.ok ga.seat (f'.fits L m) iW.seated c r p o z)
        (leaves_mono (fun y ⟨x, b, v, gb⟩ => ⟨iW.set v x gb, f'.after x (live b v)⟩)
          (leaves_rest _ ⟨ga.ok, ga.seat⟩ o u (ga.nonce n u) ((some_iff _ _).2 (.head _)) z)) s
      refine Eq.trans ?_ this
      rw [grown, PMF.bind_bind]
      exact congrArg _ (funext fun L => by rw [PMF.bind_map]; rfl)
end MoulinMajority.LightSimulator
