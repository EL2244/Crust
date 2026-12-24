import Refine.OgiveGame.Proof.Lists.Served
/-! # List and help: the text and the model behind the front give one reply -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common Lists
open Common.Hop (eval eval_map eval_bind eval_optionBind eval_optionPure eval_optionFail eval_pure eval_each)
open _root_.Ogive (Hash eval_list eval_orElse eval_need eval_up eval_test eval_H eval_ite)
set_option maxRecDepth 4000

theorem Lists.log_cons {f} {Y : Setup f} {log approved more} {e : Ogive.Entry f Y.Γ} (h : Logged log approved)
    (he : ∃ own, (e.i ∈ e.r.approvers → own = true) ∧ more = [(e.i, ⟨own, bits e.d₁, seats e.r.S, e.r.msg⟩)]) :
    Logged (e :: log) (more ++ approved) := fun x hx => by
  obtain ⟨own, a, rfl⟩ := he
  rcases List.mem_cons.1 hx with rfl | q
  exacts [⟨own, .head _, a⟩, h.more _ x q]

namespace Three
theorem same_lists {r : Request} (hr : Lists.Opens r) : Same r := by
  intro Y K g a x fit drawn s n σ i R hi z y
  have H := R.holds i hi
  rcases outcome (W := R.world) (answers a x) H (R.tidy i) (wire i) (after a n.t i (n.keepers i)) hr σ with
    ⟨ez, ey⟩ | ⟨pool, rq, l, P, d, K', ⟨id, q, hq⟩, p, -, adm, ed, ap, H', ey, ez⟩ <;> rw [← R.notes] at ez <;>
    replace ez : z = _ := ez <;> replace ey : y = _ := ey
  · rw [ez]
    exact ⟨(congrArg Prod.fst ey).symm, R.still r ((R.notes i).trans (congrArg (bare ·.2) ey.symm)) (congrArg Prod.snd ey ▸ H)⟩
  obtain ⟨all, key, et⟩ := R.keyed hq
  have close : eval g (Ogive.Three.answer a x (.score i d (.release 0 0)) σ) =
      (none, { σ with keepers := update σ.keepers i ((σ.keepers i).setList d none) }) := by
    simp only [Ogive.Three.answer, key, Option.elim_some, ev_at, Ogive.Three.score, eval_orElse, eval_optionBind, eval_need,
      Ogive.Three.enter, eval_optionFail]
    rcases (σ.keepers i).lists d with _ | L
    · rfl
    · simp only [Option.bind_some]
      rcases (σ.keepers i).pools L.pid with _ | _ <;> rfl
  generalize hk : ((σ.keepers i).setList d none).listed rq d _ l _ = k' at H'
  have lst : eval g (Ogive.list (.of a n.t) ((σ.keepers i).setList d none) rq (fun _ => True)
      fun d₁ => (⟨d₁, .listed⟩ : Ogive.Three.After Y.Γ)).run = some (d, P, k') := (eval_list ..).2 ⟨l, adm, ed, update_self .., hk.symm⟩
  have go : eval g (Ogive.Three.answer a x (.list i rq) { σ with keepers := update σ.keepers i ((σ.keepers i).setList d none) }) =
      (some (eval g (Ogive.Three.own P.p fun e => _root_.Ogive.halfOf rq.pid P.S d e P.p)),
        { σ with keepers := update σ.keepers i k', log := ⟨i, d, rq⟩ :: σ.log }) := by
    simp only [Ogive.Three.answer, eval_orElse, eval_optionBind, eval_need, key, Option.bind_some, update_self,
      Ogive.Three.list, ← et, lst, eval_up, eval_optionPure, Option.elim_some, update_idem]
  have both : eval g (((wire i).list d rq P.p).serve (handler a x) σ) = _ :=
    (ev_bind ..).trans (by rw [ev_move, close, ev_map, ev_move, go])
  rw [ev_onReply_some g _ _ _ both] at ez
  rw [ez]
  refine ⟨Eq.trans (congrArg some ?_) (congrArg Prod.fst ey).symm, R.update r ⟨rfl, rfl, rfl, rfl⟩ (fun _ c => update_of_ne c ..)
    (congrArg (fun u : Option Bytes × Keeper => bare u.2) ey).symm (by rw [show (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 = K' from congrArg Prod.snd ey]; simpa using H')
    (log_cons (e := ⟨i, d, rq⟩) R.log (ap.imp fun _ u => ⟨u.1, by
      rw [show @Request.run (shake g) (K.φ g) (s.keepers i) r = _ from ey, u.2]; rfl⟩))⟩
  have : ∀ c : Fin 3, c ≠ c + 1 ∧ c + 2 ≠ c + 1 := by decide
  rw [p.more.2.2.2.2.2.2]
  simp [own, Ogive.Three.own, this]
theorem same_list (b did gid j S ctx msg) : Same (.list b did gid j S ctx msg) := same_lists (.inl ⟨_, _, _, _, _, _, _, rfl⟩)
theorem same_help (b) : Same (.help b) := same_lists (.inr ⟨_, rfl⟩)
end Three

namespace Pairs
theorem same_lists {r : Request} (hr : Lists.Opens r) : Same r := by
  intro slots Y K g a x fit drawn s n σ i R hi next _ z y used
  have H := R.holds i hi
  have cap : σ.attempts = used ∧ used.card ≤ Y.Qa := R.used (by rcases hr with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl) _
  rcases outcome (W := R.world) (answers a x) H (R.tidy i) (wire i) (after a n.t i (n.keepers i)) hr σ with
    ⟨ez, ey⟩ | ⟨pool, rq, l, P, d, K', ⟨id, q, hq⟩, p, lk, adm, ed, ap, H', ey, ez⟩ <;> rw [← R.notes] at ez <;>
    replace ez : z = _ := ez <;> replace ey : y = _ := ey
  · rw [ez]
    exact ⟨(congrArg Prod.fst ey).symm, R.still r cap ((R.notes i).trans (congrArg (bare ·.2) ey.symm)) (congrArg Prod.snd ey ▸ H)⟩
  obtain ⟨all, key, et⟩ := R.keyed hq
  have close : eval g (Ogive.Pairs.answer a x (.flags i d 0 0 none) σ) =
      (none, { σ with keepers := update σ.keepers i ((σ.keepers i).setList d none) }) := by
    simp only [Ogive.Pairs.answer, key, Option.elim_some, ev_at, Ogive.Pairs.flags, eval_orElse, eval_optionBind, eval_need,
      eval_test]
    rcases (σ.keepers i).lists d with _ | L
    · rfl
    · simp only [Option.bind_some]
      rcases (σ.keepers i).pools L.pid with _ | _
      · rfl
      · simp only [Option.bind_some]; rw [if_neg (by omega)]; rfl
  generalize hk : ((σ.keepers i).setList d none).listed rq d _ l _ = k' at H'
  have lst : eval g (Ogive.list (.of a n.t) ((σ.keepers i).setList d none) rq (·.string.isSome)
      fun _ => (⟨rq.w, none⟩ : Ogive.Pairs.After)).run = some (d, P, k') := (eval_list ..).2 ⟨l, adm, ed, update_self .., hk.symm⟩
  have go : eval g (Ogive.Pairs.answer a x (.list i rq) { σ with keepers := update σ.keepers i ((σ.keepers i).setList d none) }) =
      (some (eval g (_root_.Ogive.halfOf rq.pid P.S d (Ogive.Pairs.groupOf P.p) P.p),
        g (.inr (.inl (.across (eval g (Ogive.Pairs.taken rq.pid P.S P.p (P.more.string.getD 0))) d)))),
        { σ with keepers := update σ.keepers i k', log := ⟨i, d, rq⟩ :: σ.log }) := by
    simp only [Ogive.Pairs.answer, eval_orElse, eval_optionBind, eval_need, key, Option.bind_some, update_self,
      Ogive.Pairs.list, ← et, lst, eval_up, eval_optionPure, Option.elim_some, update_idem, eval_bind, eval_pure, eval_H]
  have both : eval g (((wire i).list d rq P.p).serve (handler a x) σ) = _ :=
    (ev_bind ..).trans (by rw [ev_move, close, ev_map, ev_move, go])
  rw [ev_onReply_some g _ _ _ both] at ez
  rw [ez]
  refine ⟨Eq.trans (congrArg some ?_) (congrArg Prod.fst ey).symm, R.update r ⟨rfl, rfl, rfl⟩ cap (fun _ c => update_of_ne c ..)
    (congrArg (fun u : Option Bytes × Keeper => bare u.2) ey).symm (by rw [show (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 = K' from congrArg Prod.snd ey]; simpa using H')
    (log_cons (e := ⟨i, d, rq⟩) R.log (ap.imp fun _ u => ⟨u.1, by
      rw [show @Request.run (shake g) (K.φ g) (s.keepers i) r = _ from ey, u.2]; rfl⟩))⟩
  have e := p.more.2.2.2.1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (show P.more.string.isSome from adm.2.1.2.2.2.2.2.2)
  rw [e, hu]
  simp only [own, List.flatMap_cons, List.flatMap_nil, List.append_nil, ev_pure, eval_bind, eval_pure, eval_H, hu, Option.getD_some, Option.map_some,
    Option.elim_some]
  exact congrArg _ ((K.reads g 0 drawn).1 (.across _ d)).symm
theorem same_list (b did gid j S ctx msg) : Same (.list b did gid j S ctx msg) := same_lists (.inl ⟨_, _, _, _, _, _, _, rfl⟩)
theorem same_help (b) : Same (.help b) := same_lists (.inr ⟨_, rfl⟩)
end Pairs
end Refine.Ogive.Play
