import Moulin.Proof.Chain.WitLive
import Moulin.Proof.Chain.WitShut
import Moulin.Proof.Gauss.Core.Whole
import Moulin.Proof.Gauss.Live.Base
open Common.Hop Shared.Gauss.Live
noncomputable section
namespace Moulin.Proof.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Box
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy Goes Play script)
open Common.Hop (fixed_eval eval eval_bind eval_pure eval_map eval_call eval_each noDraw_bind noDraw_map noDraw_call noDraw_each chance_on via_bind via_pure via_map)
open Shared.Gauss.Core (via_each' via_call')
attribute [local irreducible] least sampleInBall first points logRatio Coin.gn each
variable {α β : Type} {C : Caps} {k : KeyState}
theorem mem_sample {p : PMF α} {a} (h : a ∈ p.support) : a ∈ (fixed table (sample p : X α)).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, (PMF.mem_support_pure_iff ..).2 rfl⟩
def wide (n : ℕ) : Fin n → ℤ := (each n fun _ => gauss sW).support_nonempty.some
theorem wide_mem (n : ℕ) : wide n ∈ (fixed table (sample (each n fun _ => gauss sW) : X _)).support :=
  mem_sample (each n fun _ => gauss sW).support_nonempty.some_mem
theorem any_mem [Fintype α] [Nonempty α] (a : α) : a ∈ (fixed table (sample (unif α) : X _)).support :=
  mem_sample (PMF.mem_support_uniformOfFintype a)
def Does (C : Caps) (x : Step) (k : KeyState) (v : x.Value) (k' : KeyState) : Prop := some (v, k') ∈ (fixed table (step C x k)).support
theorem does_move1 {j rid} (h : k.runs.lookup j = none ∧ k.runs.length ≤ C.resharings ∧ (j = 0 ∨ k.live.isSome)) :
    Does C (.mask j rid) k (k.s.1 - wide _) { k with runs := k.runs ++ [(j, ⟨rid, k.s.1 - wide _, none, none⟩)] } := by
  simp only [Does, step]; rw [if_pos h]; exact mem_bind (wide_mem _) (mem_pure _ _)
theorem does_omega {j rid D Xi} (h : k.runs.lookup j = some ⟨rid, D, none, Xi⟩) :
    Does C (.seed j) k 0 (k.put j ⟨rid, D, some 0, Xi⟩) := by
  simp only [Does, step, h]; exact Shared.Gauss.Live.mem_map _ (any_mem 0)
theorem does_move2 {j rid D ω} (h : k.runs.lookup j = some ⟨rid, D, some ω, none⟩) :
    Does C (.sums j) k (weigh 0 k.s.1 + wide _) (k.put j ⟨rid, D, some ω, some (weigh 0 k.s.1 + wide _)⟩) := by
  simp only [Does, step, h]; exact mem_bind (mem_pure table (0 : Weights)) (mem_bind (wide_mem _) (mem_pure _ _))
theorem does_opens {rid D ω Xi} (h : k.runs.lookup 0 = some ⟨rid, D, some ω, Xi⟩) (h' : k.shown = none) (s : k.s = 0) :
    Does C .publish k ((true, true), 0) { k with shown := some (0, 0), live := some (⟨rhoOf ω, 0, high 0⟩, 0) } := by
  simp only [Does, step, h, h']
  refine mem_bind (mem_pure table (0 : Mat)) (mem_bind (any_mem 0) ?_)
  rw [s, opened_zero, bits_zero, if_pos lives_zero, reduced_zero]; exact mem_pure _ _
theorem does_use {u pk T v t} (h : k.live = some (pk, T))
    (m : some (v, t) ∈ (fixed table (use C H k.cls.row k.s pk u k.tries)).support) : Does C (.use u) k v { k with tries := t } := by
  simp only [Does, step, h]; exact Shared.Gauss.Live.mem_map _ m
def block0 : Block := (fun _ => true, fun _ => (fun _ => true, fun _ => true))
def offset : Both Fp := modP (slice block0.nonce 0)
def tries0 (r : Row) (i : Fin 4) : Attempt :=
  let e := residue r (modP (slice block0.nonce i) - offset) 0; ⟨slice block0.nonce i, coin0.gn, 0, offset, e, 0 + e, .made⟩
theorem mem_block {r s pk} (h : 0 < C.blocks) : some (fun i => (tries0 r i).e, ⟨[(0, tries0 r)], []⟩) ∈
    (fixed table (use C H r s pk (.block 0 fun _ => offset) ⟨[], []⟩)).support := by
  simp only [use]; rw [if_pos ⟨rfl, h⟩]
  exact mem_bind (any_mem (block0, fun _ => (coin0, 0))) (mem_bind (mem_sample (mem_each (v := fun _ => 0) fun _ => zero_dither r))
    (mem_pure _ _))
theorem tries0_y (r) : (tries0 r 0).y = 0 := by simp only [tries0, offset, sub_self, residue_zero, add_zero]
def mu0 : Bytes := take 64 full
def pick0 (r : Row) : Pick := ⟨least r 0 0 0, take 48 full, 0⟩
theorem table_h (y) : table (.h y) = full := rfl
theorem eval_steer (r mu) : Hop.eval table (pickOffset r H 0 mu 0) = some (pick0 r) := by
  have a : Hop.eval table (each 16 fun j => take 48 <$> H (points r 0 mu 0 j)) = fun _ => take 48 full := by
    rw [eval_each]; funext j; rw [eval_map]; rfl
  have b : Hop.eval table (each 16 fun _ => sampleInBall <$> H (take 48 full)) = fun _ => 0 := by
    rw [eval_each]; funext j; rw [eval_map]; exact ball_full
  rw [pickOffset, eval_bind, a, eval_bind, b, eval_pure, first_zero]; rfl
theorem noDraw_steer (r A mu wt) : NoDraw (pickOffset r H A mu wt) := by
  unfold pickOffset
  exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => trivial
attribute [local irreducible] pickOffset
theorem mem_eval {p : X α} (h : NoDraw p) : Hop.eval table p ∈ (fixed table p).support := by
  rw [fixed_eval table h]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem mem_next1 {r s rho t1 m t τ} (h : t.get 0 0 = some τ) (st : τ.stage = .made) (y : τ.y = 0) (l : t.mus.length < C.opens) :
    some (0, { t.put 0 0 { τ with stage := .opened mu0 0 (some (pick0 r)) } with mus := mu0 :: t.mus }) ∈
      (fixed table (use C H r s ⟨rho, 0, t1⟩ (.commit 0 0 m 0 0) t)).support := by
  obtain ⟨x, gn, gr, a, e, y', stage⟩ := τ
  dsimp only at st y; subst st y
  simp only [use, h, if_pos l, image_zero, digits_zero]
  have m := mem_eval (noDraw_steer r 0 mu0 0)
  rw [eval_steer] at m
  exact mem_bind (a := mu0) (mem_eval (noDraw_mu _ _)) (mem_bind m (mem_pure _ _))
def gv0 : Fp := (2 ^ 41 : ℕ)
theorem mem_next2 {r s pk t τ mu w p} (h : t.get 0 0 = some τ) (st : τ.stage = .opened mu w p) (gn : τ.gn = coin0.gn) (gr : τ.gr = 0) :
    some (gv0, t.put 0 0 { τ with stage := .gated mu w p 0 gv0 }) ∈
      (fixed table (use C H r s pk (.test 0 0 0) t)).support := by
  obtain ⟨x, gn', gr', a, e, y', stage⟩ := τ
  dsimp only at st gn gr; subst st gn gr
  have e : ((logRatio r x s 0 : ℤ) : Fp) + (coin0.gn : ℕ) + 0 = gv0 := by rw [tilt_zero, gn_coin0, Int.cast_zero, zero_add, add_zero, gv0]
  simp only [use, h, e]; exact mem_pure _ _
theorem mem_next3 {cls : Class} {s pk t τ mu w} (h : t.get 0 0 = some τ)
    (st : τ.stage = .gated mu w (some (pick0 cls.row)) 0 gv0) (gr : τ.gr = 0) (y : τ.y = 0) :
    some (some 0, t.put 0 0 { τ with stage := .done }) ∈ (fixed table (use C H cls.row s pk (.release 0 0) t)).support := by
  obtain ⟨x, gn', gr', a, e, y', stage⟩ := τ
  dsimp only at st gr y; subst st gr y
  have z : modq ((0 : Pair).1 + scale 0 s.1) = 0 := by rw [scale_left]; funext i; simp [modq]
  simp only [use, h, pick0, if_true, if_pos (show Accepts cls.row gv0 0 from accepts0 cls), z]; exact mem_pure _ _

def Can (p : O α) (l : List KeyState) (a : α) (l' : List KeyState) : Prop :=
  (some a, l') ∈ (fixed table (p.run.serve (answer few (step few)) l)).support
theorem Can.bind {p : O α} {f : α → O β} {l a l' b l''} (h : Can p l a l') (h' : Can (f a) l' b l'') : Can (p >>= f) l b l'' := by
  show _ ∈ (fixed table ((p.run.bind fun | some a => (f a).run | none => Pure.pure none).serve (answer few (Box.step few)) l)).support
  rw [Law.serve_bind]; exact mem_bind h h'
theorem Can.pure (a : α) (l) : Can (Pure.pure a) l a l := mem_pure _ _
theorem Can.discard {p : O α} {l a l'} (h : Can p l a l') : Can (Functor.discard p) l () l' := Can.bind h (.pure _ _)
theorem answer_does {x v k'} (h : Does few x k v k') : (some v, [k']) ∈ (fixed table (answer few (step few) (.under 0 x) [k])).support :=
  Shared.Gauss.Live.mem_map (fun | some r => (some r.1, [k].set 0 r.2) | none => (none, [k])) h
theorem Can.step {x v k'} (h : Does few x k v k') : Can (.mk (call (Call.under 0 x))) [k] v [k'] :=
  mem_bind (answer_does h) (mem_pure _ _)
def blank (cls : Class) : KeyState := ⟨cls, 0, [], none, none, ⟨[], []⟩⟩
theorem answer_key (cls) : (some 0, [blank cls]) ∈ (fixed table (answer few (step few) (.key cls) [])).support := by
  simp only [answer]; rw [if_pos (by decide)]
  exact Shared.Gauss.Live.mem_map _ (mem_sample ((PMF.mem_support_map_iff ..).2 ⟨signs0, PMF.mem_support_uniformOfFintype _, key_zero⟩))
def up (z : Ora) : Prog Call Call.Reply z.Ans := call (Call.ora z)
theorem serve_up (p : X α) (l) : (p.via up).serve (answer few (step few)) l = (·, l) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z f ih => exact congrArg (Prog.ask z) (funext ih)
theorem Can.ora {p : X (Option α)} {a} (h : some a ∈ (fixed table p).support) (l) : Can (.mk (p.via up)) l a l := by
  show _ ∈ (fixed table ((p.via up).serve _ l)).support
  rw [serve_up]; exact Shared.Gauss.Live.mem_map _ h
theorem Can.lift {p : X α} {a} (h : a ∈ (fixed table p).support) (l) : Can (.lift (p.via up)) l a l := by
  have := Can.ora (Shared.Gauss.Live.mem_map some h) l
  rwa [Hop.via_map] at this
theorem digest_up (pk m) : digest (fun y => call (Call.ora (.h y))) pk m = (digest H pk m).via up := by
  simp only [digest, Hop.via_bind, Hop.via_pure, via_call']; rfl
theorem steer_up (r A mu wt) : pickOffset r (fun y => call (Call.ora (.h y))) A mu wt = (pickOffset r H A mu wt).via up := by
  simp only [pickOffset, Hop.via_bind, Hop.via_pure, via_each', Hop.via_map, via_call']; rfl
end Moulin.Proof.Chain
