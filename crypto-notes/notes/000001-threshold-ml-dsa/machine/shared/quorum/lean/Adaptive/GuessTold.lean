import Adaptive.GuessDef
import Lang.MachineFacts
/-! The length of the secret part of a reply shows just before it. -/
namespace Threshold.Moulin.Guess
open Skel Lang LazyTools

theorem wrote_snoc {σ : Type} (l : List (Ev σ)) (e : Ev σ) : wrote (l ++ [e]) = match e with
    | .leak x => (x, (wrote l).2) | .reply o _ => ((wrote l).1, if (wrote l).1 = [0] then (wrote l).2 else (wrote l).2 ++ [o]) | _ => wrote l := by
  unfold wrote; rw [List.foldl_append]; cases e <;> rfl
theorem Told.snoc {l : Events} (h : Told l) {e : Ev Store} (k : ∀ a b, e = .reply a b → (wrote l).1 = [b.length]) : Told (l ++ [e]) := by
  unfold Told replies at *
  rw [wrote_snoc, List.filterMap_append, List.filter_append, List.map_append, ← h]
  cases e <;> first | exact (List.append_nil _).symm | skip
  next a b => cases b <;> simp [k _ _ rfl]
def tells : MRel (StateT Events Orc) _root_.Id where
  R x _ := ∀ l, Told l → Rets (fun r : _ × Events => Told r.2) (x.run l)
  pure _ _ h := h
  bind hx hf l h := (hx l h).bind fun r => hf r.1 r.2
/-- The sink, but for replies. -/
def mute : Ev Store → StateT Events Orc Unit | .reply .. => pure () | e => emitP e
theorem tells_mute (e : Ev Store) : tells.R (mute e) () := by cases e <;> first | exact fun _ h => h.snoc nofun | exact fun _ h => h
theorem tells_reply (s : Lang.St) (a : Bytes) (x : Slice) (y) : tells.opt.R (region emitP s x >>= fun r => do
    (emitP (.reply a (s.read r).toList) : StateT Events Orc Unit); pure s) y := by
  intro l h
  unfold region Lang.shown Lang.value Lang.check
  cases x.off.eval s with
  | none => exact (h.snoc (e := .leak (x.off.leak s)) nofun).snoc (e := .fault) nofun
  | some i =>
    have h := ((h.snoc (e := .leak (x.off.leak s)) nofun).snoc (e := .leak [i]) nofun).snoc (e := .leak (x.len.leak s)) nofun
    cases x.len.eval s with
    | none => exact h.snoc (e := .fault) nofun
    | some n =>
      have h := h.snoc (e := .leak [n]) nofun
      by_cases c : i + n ≤ (s.arr x.a).size
      · have := h.snoc (e := .reply a (s.read ⟨x.a, i, n⟩).toList) fun _ b e => by
          cases e; rw [wrote_snoc]; simp [St.read, slice]; omega
        simp only [pure_bind, bind_assoc, decide_eq_true c, if_true]
        exact this
      · simp only [pure_bind, bind_assoc, decide_eq_false c, Bool.false_eq_true, if_false]
        exact h.snoc (e := .fault) nofun
theorem tells_exec (c : Stmt) (s : Lang.St) : tells.opt.R (exec Lang.askP emitP c s) (exec (fun _ _ => 0) (fun _ => ()) c s) := by
  let M := tells; have he := tells_mute
  induction c generalizing s with
  | skip => exact M.opt.pure _
  | seq a b iha ihb => exact M.opt.bind (iha s) fun t => ihb t
  | set x e => exact M.opt.bind (M.value he _ _) fun _ => M.opt.pure _
  | put a i e => exact M.opt.bind (M.shown he _ _) fun _ => M.opt.bind (M.value he _ _) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _
  | ite c a b iha ihb =>
    refine M.opt.bind (M.shown he _ _) fun v => ?_
    by_cases h : v = 0
    · simp only [h, if_true]; exact ihb s
    · simp only [h, if_false]; exact iha s
  | «for» i lo hi body ih => exact M.opt.bind (M.shown he _ _) fun _ => M.opt.bind (M.shown he _ _) fun _ => M.loop (fun _ _ => ih _) _ _ _
  | call h body res x args arrs ih =>
    exact M.opt.bind (M.opt.mapM (M.value he s) _) fun _ => M.opt.bind (M.opt.mapM (M.region he s) _) fun _ =>
      M.opt.bind (M.check he _) fun _ => M.opt.bind (ih _) fun _ => M.opt.bind (M.value he _ _) fun _ => M.opt.pure _
  | xof d dst parts =>
    exact M.opt.bind (M.opt.mapM (M.region he s) _) fun _ => M.opt.bind (M.region he _ _) fun _ =>
      M.opt.bind (M.lift (he (.hash ..))) fun _ => M.opt.bind (M.lift (M.xof (ask := Lang.askP) (ask' := fun _ _ => 0) (fun _ _ h _ => h) _ _ _)) fun _ => M.opt.pure _
  | reveal x e => exact M.opt.bind (M.value he _ _) fun _ => M.opt.bind (M.lift (he (.reveal _))) fun _ => M.opt.pure _
  | reveals dst src =>
    exact M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.check he _) fun _ =>
      M.opt.bind (M.lift (he (.reveal _))) fun _ => M.opt.pure _
  | commit a b c =>
    exact M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.check he _) fun _ =>
      M.opt.bind (M.lift (he (.commit _))) fun _ => M.opt.pure _
  | reply a b => exact M.opt.bind (M.region he _ _) fun _ => tells_reply _ _ _ _
  | stop => exact M.fail
theorem told (p : Lang.Proc) (ins : List Bytes) : Rets Told (p.events ins) :=
  (tells.bind (y := none) (tells.opt.bind (tells.check tells_mute _) fun _ => tells_exec _ _) (fun _ => tells.pure ()) [] rfl).map fun _ => id
end Threshold.Moulin.Guess
