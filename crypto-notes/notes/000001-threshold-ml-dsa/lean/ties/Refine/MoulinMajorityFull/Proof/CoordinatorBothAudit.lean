import Refine.MoulinMajorityFull.Proof.CoordinatorBothRunState
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyAudit
open Refine.MoulinMajorityFull.Coordinator.Early MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open Refine.MoulinMajorityFull.Coordinator.Early (seedInput failsAt namesAt dithsAt fit_congr rounders_old getD_idxOf pieces_of_flatten piece_of_flatten took_nu computes_gAt computes_anyM computes_filterM computes_mapM computes_each asked_filterM asked_anyM)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l l' : Link G}
  {p p' : PreCommit G (PrepResult G)} {key : KeyInfo} {nu dr : Bytes} {D : RunState G} {m : Party G → ByteBlame.Parts G} {v : ByteBlame.View G} {r r' : Broadcast G}

variable (hb : Packed t) (S : Stood X t i parts h l p) (three : h.length = 3) (S' : Stood X t i parts (h ++ [(l, m, v, r')]) l' p')
  (hl : l' = (Early.took X l v).1) (d : Desks t key nu dr (h ++ [(l, m, v, r')]) l' D)
include hb S three S' hl d
theorem seeds_eq (u : j ∈ t.rounders) : D.seeds j = seedsAt l m j := by
  have he : (h ++ [(l, m, v, r')])[3]? = some (l, m, v, r') := three ▸ List.getElem?_concat_length
  obtain ⟨rfl, n, tr, fit', -⟩ := S'.at he
  dsimp only at n tr fit'
  have o := rounders_old u
  obtain ⟨a, b⟩ := (octets_size hb tr fit' o).2 n u
  have e : l'.audited = l.audited := hl ▸ if_neg (show l.n + 1 ≠ 3 by omega)
  rw [RunState.seeds, d.at he, d.l, S'.task, e, seedsAt, octets_eq hb tr fit' o (.inr (.inr n))]
  simp only [cargoAt, Cargo.entry, Board.held, boardAt, (fields_at hb tr).2.2.2.1 n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ,
    List.getD_cons_zero, getD_idxOf _ _ (mem_olds.2 o)]
  rw [← a]; exact congrArg _ (pieces_of_flatten b)
theorem fails_eq (u : j ∈ t.rounders) : D.fails j = (seedsAt l m j).anyM fun y =>
    gAt "seed" (seedInput t h j y) >>= fun s => pure (decide (s.read 0 192 ≠ (h.octets 0 j).getD y.1 [])) := by
  obtain ⟨e, he⟩ : ∃ e, h[0]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have he' : (h ++ [(l, m, v, r')])[0]? = some e := by rwa [List.getElem?_append_left (by omega)]
  have o := rounders_old u
  rw [RunState.fails, seeds_eq hb S three S' hl d u, d.at he', d.l, S'.task]
  obtain ⟨rfl, n, tr, fit', word, -, ev, -⟩ := S.at he
  obtain ⟨a, b⟩ := nonces_eq (word := word) (given := (typed e.1.task (h.take 0)).gives e.1.task (e.1.n + 1) (bodies e.1.task e.2.1)) hb tr fit' n
  have nonce : ((cargoAt e.1.task ((h ++ [(l, m, v, r')]).take 0) e).common.drop (64 * e.1.task.partyList.idxOf j)).take 64 = (e.2.1 j)[0]?.elim [] (·.2.headD []) := by
    rw [cargoAt, ev, viewOf, a, piece_of_flatten b, getD_idxOf _ _ (mem_olds.2 o), atN]
    cases (e.2.1 j)[0]? <;> rfl
  have told (c) : (((cargoAt e.1.task ((h ++ [(l, m, v, r')]).take 0) e).entry e.1.task 1 j).drop (192 * c)).take 192 = (h.octets 0 j).getD c [] := by
    rw [RoundLog.octets, he, Option.elim_some, octets_eq hb tr fit' o (.inl n), ← piece_of_flatten ((octets_size hb tr fit' o).1 n)]
    simp only [cargoAt, Cargo.entry, Board.held, boardAt, (fields_at hb tr).1 n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ,
      List.getD_cons_zero, getD_idxOf _ _ (mem_olds.2 o)]
    rfl
  simp only [nonce, told, seedInput, he, Option.elim_some]
theorem passes_iff (hr : r = D.drawn) : D.Passes (fun j => MoulinMajority.unpack [(false, 40), (true, 40)] ((D.past.getD 3 {}).entry t 2 j))
    (fun j c => (((dithsAt X l m).lookup j).getD []).lookup c) ↔ Early.Bounded X l h m r := by
  have he : (h ++ [(l, m, v, r')])[3]? = some (l, m, v, r') := three ▸ List.getElem?_concat_length
  have dy : D.dy = (typed t h).roundingSum t := (dy_eq hb S' d (by simp [three])).trans (funext fun n => by
    simp only [RoundLog.roundingSum, typed, List.getElem?_map, List.getElem?_append_left (show 2 < h.length by omega)])
  obtain ⟨rfl, n, tr, fit', -⟩ := S'.at he
  dsimp only at n tr fit'
  have told : fit G.point l.task.signers l.task.f (fun j => MoulinMajority.unpack [(false, 40), (true, 40)] ((D.past.getD 3 {}).entry l.task 2 j)) =
      fit G.point l.task.signers l.task.f fun j => (m j).toCoordinator := fit_congr fun j o => by
    rw [told_four hb tr fit' o n, d.at he]
    simp only [cargoAt, Cargo.entry, Board.held, boardAt, (fields_at hb tr).2.2.2.1 n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ,
      List.getD_cons_zero, n]
    rw [if_neg (by simp), getD_idxOf _ _ (mem_olds.2 (l.task.keepers_subset o))]
    rfl
  unfold RunState.Passes Early.Bounded RoundLog.audit
  simp only [d.l, S'.task, told, dy, hr]
theorem audit_rest (hr : r = D.drawn) {α : Type} {P : Prg α} {τ} {f : Unit → Prg α} (R : Rest X P τ (D.audit >>= f)) :
    (namesAt X l h m ≠ [] → Rest X P τ (found { blamed := (namesAt X l h m).map G.point })) ∧
    (namesAt X l h m = [] → (Early.Bounded X l h m r → Rest X P τ (f ())) ∧ (¬ Early.Bounded X l h m r → Rest X P τ (halt .fail)) ∧
      ∀ log, asked X P.run (taped τ) ⊆ log → Audited X log t (h ++ [(l, m, v, r')])) := by
  have tl := S.task
  have one (j) (y : ℕ × Bytes) : Computes X (gAt "seed" (seedInput t h j y) >>= fun s =>
      pure (decide (s.read 0 192 ≠ (h.octets 0 j).getD y.1 []))) (failsAt X t h j y) := (computes_gAt _ _).bind (computes_pure _)
  have each (j) (u : j ∈ t.rounders.sort (· ≤ ·)) : Computes X (D.fails j) ((seedsAt l m j).any (failsAt X t h j)) := by
    rw [fails_eq hb S three S' hl d ((mem_sort _).1 u)]; exact computes_anyM _ fun y _ => one j y
  have names : Computes X ((t.rounders.sort (· ≤ ·)).filterM D.fails) (namesAt X l h m) := by
    rw [namesAt, tl]; exact computes_filterM _ each
  have diths : Computes X ((t.rounders.sort (· ≤ ·)).mapM fun j => (j, ·) <$> (D.seeds j).mapM fun (c, x) => (c, ·) <$> D.dithers j c x)
      (dithsAt X l m) := by
    rw [dithsAt, tl]
    refine computes_mapM _ fun j u => Computes.map _ ?_
    rw [seeds_eq hb S three S' hl d ((mem_sort _).1 u)]
    refine computes_mapM _ fun y _ => Computes.map _ ?_
    have e : ({ D.l with party := j } : Link G).dither y.1 = ({ l with party := j } : Link G).dither y.1 := by
      have n := S.n
      simp only [Link.dither, d.l, hl, took_sid, took_nu, if_neg (show l.n ≠ 0 by omega), if_neg (show l.n + 1 ≠ 2 by omega)]
      rfl
    rw [RunState.dithers, ditherAt, e, d.l, S'.task, tl]
    exact (computes_each 8 fun _ => computes_gAt _ _).map _
  unfold RunState.audit at R
  simp only [d.l, S'.task, LawfulMonad.bind_assoc] at R
  have R₁ := R.computes names
  refine ⟨fun c => R₁.of_eq (by rw [if_pos c]; rfl), fun c => ?_⟩
  rw [if_neg (not_not.2 c), LawfulMonad.bind_assoc] at R₁
  have R₂ := R₁.computes diths
  rw [← passes_iff hb S three S' hl d hr]
  refine ⟨fun b => R₂.of_eq (by rw [need, if_pos b, pure_bind]), fun b => R₂.of_eq (by rw [need, if_neg b]; rfl), ?_⟩
  intro log sub e he j u y hy
  rw [← three, List.getElem?_concat_length] at he
  cases he
  have u' := (mem_sort (· ≤ ·)).2 u
  have no : (seedsAt l m j).any (failsAt X t h j) = false := by
    rw [namesAt, tl, List.filter_eq_nil_iff] at c
    simpa using c j u'
  have e0 : (h ++ [(l, m, v, r')])[0]? = h[0]? := List.getElem?_append_left (by omega)
  simp only [RoundLog.octets, e0]
  refine ⟨sub (R.asked names (asked_filterM _ each j u' ?_)), by simpa [failsAt, seedInput, RoundLog.octets] using List.any_eq_false.1 no y hy⟩
  rw [fails_eq hb S three S' hl d u]
  exact asked_anyM _ (fun y _ => one j y) no y hy (List.mem_singleton_self _)
end Refine.MoulinMajorityFull.Coordinator.Both
