import MoulinCores.Proof.Engine.KeyedFirst.KeysBlend
import SeedEngine.Keyed.Proof.EachKey

/-! # First kind on keys: keys give way to uniform values -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With Desk look cover testing)
open SeedEngine.Keyed.Proof
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move isAfter Keeps dress unname releases_sender anyDraws)
open Run.Swap (lift serve_quiet aside_serve)
open Run.Stack (Firm Step keysOf derive_eq known_step map_congr_leaves serve_stacked blend)
open Client (Owned)
attribute [local instance] anyDraws
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  {L : Later K} {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} {w : K.Lots Z}
  (ν : Vec 5 Short → PMF Pair) (N : Counts) {o : p.Party → L.Key} (key : Key)
  {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) {pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)}
  {ans : (z : L.Key × Pad p F.Dg) → Prog Q A (z.2.Val F.rings)}
open Run.Keyed (starPr)
open Run.Stack (exposedBare exposed_law goal_bare)
open SeedEngine.Keyed (mixed mixing answering)
open scoped ENNReal
attribute [local irreducible] playBy run
/-- Keys that are cut from a table which nothing else reads, beside further uniform keys. -/
theorem cut_same {T M M' V : Type} {Y : T → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [Fintype ((l : T) → Y l)] [Fintype M] [Fintype V] [Nonempty V]
    [Fintype (M' → V)] [Fintype (M ⊕ M' → V)] {lab : M → T} (inj : Injective lab) (cut : (a : M) → Y (lab a) → V) (hcut : ∀ a, (unif _).map (cut a) = unif V)
    (play : (M ⊕ M' → V) → Prog Q A α) : (sample (unif ((l : T) → Y l)) >>= fun g => sample (unif (M' → V)) >>= fun o =>
      play (Sum.elim (fun a => cut a (g (lab a))) o)).Same (sample (unif (M ⊕ M' → V)) >>= play) := by
  refine .trans (fun σ h s => ext_mean fun φ => ?_) (Same.sample_unif_equiv (Equiv.sumArrowEquivProdArrow M M' V).symm play)
  simp only [mean_lawWith_sample_seq]
  rw [Streams.mean_cut inj cut hcut (fun k _ => mean (unif (M' → V)) fun o => mean (lawWith h (play (Sum.elim k o)) s) φ) fun _ _ _ _ => rfl, mean_unif_prod]
  simp only [mean_const]
  rfl
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
/-- The run above the stack is the game with `relay`, if the answers fit for all own keys. -/
theorem run_same {pad : (p.Party → L.Key) → (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)} (fits : ∀ o, Answers L Z w o (pad o) ans) :
    (Prod.fst <$> (run panel L ν N show' P).serve (below X L opens Z w emb ans) (K.first Z w)).Same
      (sample (unif (p.Party → L.Key)) >>= fun o => playBy panel X L opens Z w ν N (wayOn panel L Z w emb (pad o)) show' P) := by
  refine (((run_ahead panel ν N show' P).serve _ _).map _).trans (.of_eq ?_)
  simp only [serve_seq, serve_sample, bind_map_left, map_bind]
  exact congrArg _ (funext fun o => run_seen panel X opens ν N emb (fits o) show' P)
variable (L) in
/-- The values under the keys `k`. -/
def underKeys (k : Sym2 p.Party ⊕ p.Party → L.Key) (z : Pad p F.Dg) : Prog (F.setting C C').Both (Both.Ans _) (z.Val F.rings) := pure (L.pad (k z.key) z)
variable (L Z) in
/-- The game with `relay`, under the keys `k`. -/
def keyedPlay (k : Sym2 p.Party ⊕ p.Party → L.Key) : Prog (F.setting C C').Both (Both.Ans _) Prop :=
  sample (K.lots Z) >>= fun w => Prod.fst <$> playBy panel X L opens Z w ν N (wayOn panel L Z w call (underKeys L k)) show' P
variable (L) in
/-- A value under a hidden key is a call. -/
def hide : (c : K.Port B ⊕ L.Key × Pad p F.Dg) → Prog (K.Port B ⊕ Pad p F.Dg) (Two (Port.Ans RB) (Pad.Val F.rings)) (L.Ans RB c)
  | .inl c => call (R := Two (Port.Ans RB) (Pad.Val F.rings)) (.inl c)
  | .inr z => if z.2.key ∈ hidden C then call (R := Two (Port.Ans RB) (Pad.Val F.rings)) (.inr z.2) else pure (L.pad z.1 z.2)
theorem bare_eq (out) : bare panel X L ν N show' opens Z out P = out <$> K.exposed X opens Z ((run panel L ν N show' P).via (hide L)) := by
  unfold bare
  congr! 3
  funext c; cases c <;> rfl
theorem own_hidden {j : p.Party} (h : j ∉ C) (d : F.Dg) : (Pad.own j d).key ∈ hidden C := inr_mem_disjSum.2 (mem_compl.2 h)
/-- The run with calls under hidden keys, where `g` answers all calls. -/
theorem hidden_same (g : (c : (F.setting C C').Both ⊕ Pad p F.Dg) → Prog Q A (Low F C C' c)) :
    ((exposedBare K X opens Z ((run panel L ν N show' P).via (hide L))).via g).Same (sample (K.lots Z) >>= fun w =>
      playBy panel X L opens Z w ν N (wayOn panel L Z w (fun c => g (.inl c)) fun z => g (.inr z)) show' P) := by
  rw [exposedBare, via_bind, via_sample]
  refine .right _ fun w => .trans (.of_eq ?_) ((run_same panel X opens ν N (fun c => g (.inl c)) show' P (pad := fun _ z => g (.inr z))
    (ans := fun z => if z.2.key ∈ hidden C then g (.inr z.2) else pure (L.pad z.1 z.2)) fun o => ⟨fun s j i z _ => ?_, fun j d h => if_pos (own_hidden h d)⟩).trans
    (Same.sample_const _ _))
  · rw [via_map, via_serve, serve_via]
    congr; funext c s
    rcases c with c | z
    · simp only [hide, serve_call, lift, below, via_via, via_call]
    · simp only [hide, below]
      split
      · simp only [serve_call, lift, via_map, via_call]
      · rfl
  · unfold asked; split <;> rfl
variable (L Z) in
/-- The game above the stack. -/
def realPlay (w : K.Lots Z) : Prog (F.setting C C').Both (Both.Ans _) Prop :=
  Prod.fst <$> Prod.fst <$> (run panel L ν N show' P).serve (below X L opens Z w call fun z => pure (L.pad z.1 z.2)) (K.first Z w)
theorem game_eq : Prod.fst <$> (game panel L ν N show' P).serve (Run.Stack.bare K X opens Z w) (K.first Z w) = realPlay panel X L opens Z ν N show' P w := by
  rw [game, serve_map, serve_via, realPlay, Functor.map_map, Functor.map_map]
  refine congrArg (fun h => _ <$> (run panel L ν N show' P).serve h _) (funext fun c => funext fun s => ?_)
  rcases c with c | z
  exacts [(serve_call ..).trans (via_self _).symm, rfl]
variable (L) in
/-- The label of the layer key of a pair. -/
def layerAt (a : Sym2 p.Party) : K.streams.long.Label := .inr (.inr (.inl a), L.label)
theorem fits_blend (g : K.streams.long.Streams) (o) : Answers L Z (blend Z {L.label} w g) o (underKeys L (Sum.elim (fun a => L.cut (g (layerAt L a))) o))
    fun z => pure (L.pad z.1 z.2) := by
  refine ⟨fun s j i z hz => ?_, fun _ _ _ => rfl⟩
  unfold asked
  split
  · next h =>
    have q : s(j, i) ∈ quiet C := inl_mem_disjSum.1 (hz ▸ h)
    rw [keysOf, if_neg fun y => (mem_filter.1 q).2.2 (by simp [y]), Run.Stack.known_hidden Z {L.label} w g rfl ((Run.Stack.hidden_pair _).2 q), underKeys, hz]
    rfl
  · rfl
variable (L Z) in
/-- The game with `relay` on the tables `w`, under the keys `k`. -/
def playAt (w : K.Lots Z) (k : Sym2 p.Party ⊕ p.Party → L.Key) : Prog (F.setting C C').Both (Both.Ans _) Prop :=
  Prod.fst <$> playBy panel X L opens Z w ν N (wayOn panel L Z w call (underKeys L k)) show' P
theorem real_blend (g) : (realPlay panel X L opens Z ν N show' P (blend Z {L.label} w g)).Same (sample (unif (p.Party → L.Key)) >>= fun o =>
    playAt panel X L opens Z ν N show' P w (Sum.elim (fun a => L.cut (g (layerAt L a))) o)) := by
  refine ((run_same panel X opens ν N call show' P (fits_blend (L := L) (w := w) g)).map Prod.fst).trans (.of_eq ?_)
  rw [map_bind]
  exact congrArg _ (funext fun o => congrArg _ (play_blend ..))
theorem layer_same (cut : (unif _).map L.cut = unif L.Key) (play : (Sym2 p.Party ⊕ p.Party → L.Key) → Prog Q A α) :
    (sample (unif K.streams.long.Streams) >>= fun g => sample (unif (p.Party → L.Key)) >>= fun o =>
      play (Sum.elim (fun a => L.cut (g (layerAt L a))) o)).Same (sample (unif (Sym2 p.Party ⊕ p.Party → L.Key)) >>= play) :=
  @cut_same _ _ _ _ _ _ _ K.streams.long.Ans (Keying.fin _) (Keying.some _) (_) _ _ _ (_) (_) (layerAt L) (fun a b y => by cases y; rfl) (fun _ => L.cut)
    (fun a => (congrArg (fun i => (@unif _ i (Keying.some _ (layerAt L a))).map L.cut) (Subsingleton.elim _ _)).trans cut) play
attribute [local irreducible] realPlay playAt in
theorem real_same (cut : (unif _).map L.cut = unif L.Key) : (sample (K.lots Z) >>= realPlay panel X L opens Z ν N show' P).Same
    (sample (unif (Sym2 p.Party ⊕ p.Party → L.Key)) >>= fun k => sample (K.lots Z) >>= fun w => playAt panel X L opens Z ν N show' P w k) :=
  (Run.Stack.lots_blend Z {L.label} _).trans ((Same.right _ fun _ => (Same.right _ (real_blend panel X opens ν N show' P)).trans (layer_same cut _)).trans
    (Same.sample_swap _ _ _))
theorem goal_keys (cut : (unif _).map L.cut = unif L.Key) :
    Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (game panel L ν N show' P)) =
      starPr X (sample (unif (Sym2 p.Party ⊕ p.Party → L.Key)) >>= keyedPlay panel X L opens Z ν N show' P) := by
  refine Eq.trans ?_ (((real_same panel X opens ν N show' P cut).via _).pr _)
  rw [goal_bare, via_bind, via_sample]
  simp only [game_eq]
/-- Whatever answers the calls under hidden keys, values may be handed in at their entries. -/
theorem bare_pr {τ : Type} {h : (c : (F.setting C C').Both ⊕ Pad p F.Dg) → τ → Prog (F.setting C C').Both (Both.Ans _) (Low F C C' c × τ)}
    (pass : ∀ c t, h (.inl c) t = (·, t) <$> call c) (off : ∀ l t, (h (.inr l) t).Calls Enters.touches 0) (t : τ) (out) :
    (func X.profile X.matching).law (Prod.fst <$> (bare panel X L ν N show' opens Z out P).serve h t) = (func X.profile X.matching).law
      ((out <$> Prod.fst <$> (exposedBare K X opens Z ((run panel L ν N show' P).via (hide L))).serve h t).via (Enters.passing fun _ => ())) := by
  rw [bare_eq, serve_map, Functor.map_map, via_map, Env.law_map _ out, ← exposed_law K X opens Z _ pass off t, ← Env.law_map, Functor.map_map]
theorem mixed_keys : (func X.profile X.matching).Pr (mixed L.pad Pad.key ∅ (bare panel X L ν N show' opens Z Prod.fst P)) =
    starPr X (sample (unif (Sym2 p.Party ⊕ p.Party → L.Key)) >>= keyedPlay panel X L opens Z ν N show' P) := by
  rw [Streams.mixed_none, starPr, via_bind, via_sample, Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq]
  congr 3
  · congr!
  funext k
  let g := answering (RO := Both.Ans (F.setting C C')) fun z : Pad p F.Dg => L.pad (k z.key) z
  have := bare_pr panel X opens ν N show' P (L := L) (Z := Z) (h := fun c (t : Unit) => (·, t) <$> g c) (fun _ _ => rfl) (fun _ _ => trivial) () Prod.fst
  simp only [serve_still, Functor.map_map, id_map'] at this
  rw [this]
  refine Same.env_law (Same.via (((hidden_same panel X opens ν N show' P g).map _).trans (.of_eq ?_)) _) _
  rw [map_bind]; rfl
variable (L Z) in
/-- The first middle game, with all titles. -/
def randomRun : Prog (F.setting C C').Both (Both.Ans _) (Prop × List (Title F.rings F.Dg)) := aside (fun z : Pad p F.Dg => unif (z.Val F.rings))
  (sample (K.lots Z) >>= fun w => playBy panel X L opens Z w ν N (peeking panel L Z w) show' P)
theorem aside_bare (out) : (func X.profile X.matching).Pr (aside (fun z : Pad p F.Dg => unif (z.Val F.rings)) (bare panel X L ν N show' opens Z out P)) =
    (func X.profile X.matching).Pr (out <$> (randomRun panel X L opens Z ν N show' P).via (Enters.passing fun _ => ())) := by
  rw [aside, Env.Pr, bare_pr panel X opens ν N show' P (fun _ _ => rfl) (fun l t => (Run.Stack.calls_keeps _ _ (.inr l) t)), ← via_map]
  refine congrArg (fun x : PMF Prop => (x True).toReal) (Same.env_law (Same.via (.map (Run.Swap.same_aside _ ?_) _) _) _)
  have := hidden_same panel X opens ν N show' P (L := L) (Z := Z) call
  rw [via_self] at this
  exact this
theorem bare_hidden (out) : (bare panel X L ν N show' opens Z out P).Calls (Sum.elim (fun _ => false) fun z => z.key ∉ hidden C) 0 := by
  rw [bare_eq, Run.Stack.exposed_eq]
  refine Calls.map (Calls.sample_bind fun w => Calls.map (Run.Stack.serve_one (o := Sum.elim (fun _ => false) fun z : Pad p F.Dg => z.key ∉ hidden C) ?_
    (Run.Stack.via_none ?_ _ 0) _))
  · rintro (c | z) s
    exacts [Run.Stack.via_none (fun _ => Calls.call_zero rfl 0) _ _, (Calls.call _).map]
  · rintro (c | z)
    · exact Calls.call_zero rfl _
    · simp only [hide]
      split
      · next h => exact Calls.call_zero (by simpa using h) _
      · trivial

theorem stepKeys : StepKeys := fun p F panel C C' K X L N ν Y show' B RB opens Z P cut => by
  have each := eachKey _ _ _ _ _ _ (func X.profile X.matching) L.pad Pad.key ∅ (hidden C) (bare panel X L ν N show' opens Z Prod.fst P) (empty_subset _)
  rw [mixed_keys, ← goal_keys panel X opens ν N show' P cut, (Streams.mixed_all L.pad Pad.key _ (by convert bare_hidden panel X opens ν N show' P (L := L) (Z := Z) Prod.fst)).pr, aside_bare]
    at each
  simp only [sdiff_empty] at each
  have split := (func X.profile X.matching).pr_le_add_of_imp ((randomRun panel X L opens Z ν N show' P).via (Enters.passing fun _ => ())) (A := Prod.fst)
    (B := Clean L) (C := fun o => ∃ t ∈ o.2, ∃ t' ∈ o.2, t ≠ t' ∧ L.digest t = L.digest t') fun a _ h => (Classical.em _).symm.imp_left fun y => ⟨h, y⟩
  have clean : starPr X (sample (K.lots Z) >>= fun w => closedLow panel X L opens Z w ν N show' P) =
      (func X.profile X.matching).Pr (Clean L <$> (randomRun panel X L opens Z ν N show' P).via (Enters.passing fun _ => ())) := by
    rw [starPr, ← via_map]
    congr 2
    simp only [randomRun, closedLow, aside, serve_seq, serve_sample, serve_map, bind_map_left, map_bind, Functor.map_map]
  rw [error, aside_bare, clean]
  linarith

end MoulinCores.Run.First.Keyed
