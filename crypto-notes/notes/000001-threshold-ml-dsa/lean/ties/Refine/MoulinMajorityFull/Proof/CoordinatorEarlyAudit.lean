import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyRunState
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed seedsAt)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l l' : Link G}
  {p p' : PreCommit G (PrepResult G)} {key : KeyInfo} {nu dr : Bytes} {D : RunState G} {m : Party G → ByteBlame.Parts G} {v : ByteBlame.View G} {r r' : Broadcast G}

def seedInput (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (j : Party G) (y : ℕ × Bytes) : List Bytes :=
  [y.2, h[0]?.elim [] fun e => (e.2.1 j)[0]?.elim [] (·.2.headD []), le 2 (t.number j), le 2 y.1]
def failsAt (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (j : Party G) (y : ℕ × Bytes) : Bool :=
  decide ((X.gOf "seed" (seedInput t h j y)).read 0 192 ≠ (h.octets 0 j).getD y.1 [])
def namesAt (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (m : Party G → ByteBlame.Parts G) : List (Party G) :=
  (l.task.rounders.sort (· ≤ ·)).filter fun j => (seedsAt l m j).any (failsAt X l.task h j)
def ditherAt (X : Tables) (l : Link G) (j : Party G) (y : ℕ × Bytes) : Pair :=
  ditherOf l.task.roundingRow (nth fun c : Fin 8 => X.gOf "dither" (y.2 :: { l with party := j }.dither y.1 ++ [le 2 c]))
def dithsAt (X : Tables) (l : Link G) (m : Party G → ByteBlame.Parts G) : List (Party G × List (ℕ × Pair)) :=
  (l.task.rounders.sort (· ≤ ·)).map fun j => (j, (seedsAt l m j).map fun y => (y.1, ditherAt X l j y))
def Bounded (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (m : Party G → ByteBlame.Parts G) (r : Broadcast G) : Prop :=
  ((typed l.task h).audit l.task r fun j => { toCoordinator := (m j).toCoordinator, seeds := fun c => (((dithsAt X l m).lookup j).getD []).lookup c }).2

theorem evals_names : Evals X ((l.task.rounders.sort (· ≤ ·)).filterM fun j => h.fails l j (seedsAt l m j)) (namesAt X l h m) :=
  evals_filterM _ fun j _ => evals_anyM _ fun _ _ => (evals_gAt _ _).bind (evals_pure _)
theorem evals_diths (hn : l.ditherSalt ≠ []) : Evals X ((l.task.rounders.sort (· ≤ ·)).mapM fun j =>
    (j, ·) <$> (seedsAt l m j).mapM fun x => (x.1, ·) <$> dithers l j x.1 x.2) (dithsAt X l m) :=
  evals_mapM _ fun j _ => (evals_mapM _ fun y _ => Evals.map _ (by
    rw [dithers, if_neg hn]; exact (evals_each 8 fun _ => evals_gAt _ _).map _)).map _
theorem fit_congr {s : Finset (Party G)} {f} {x y : Party G → Vals} (e : ∀ j ∈ s, x j = y j) : fit G.point s f x = fit G.point s f y := by
  have : (fun c => ∀ j ∈ s, x j = curve f c (G.point j)) = fun c => ∀ j ∈ s, y j = curve f c (G.point j) :=
    funext fun c => propext (forall₂_congr fun j u => by rw [e j u])
  unfold fit
  simp only [this]

variable (hb : Plain t) (S : Stood X t i parts h l p) (three : h.length = 3) (S' : Stood X t i parts (h ++ [(l, m, v, r')]) l' p')
  (hl : l' = (took X l v).1) (d : Desks t key nu dr (h ++ [(l, m, v, r')]) l' D)
include hb S three S' hl d
theorem seeds_eq (u : j ∈ t.rounders) : D.seeds j = seedsAt l m j := by
  have he : (h ++ [(l, m, v, r')])[3]? = some (l, m, v, r') := three ▸ List.getElem?_concat_length
  obtain ⟨rfl, n, tr, fit', -⟩ := S'.each _ _ he
  dsimp only at n tr fit'
  have o := rounders_old u
  obtain ⟨a, b⟩ := (octets_size hb tr fit' o).2 n u
  have e : l'.audited = l.audited := hl ▸ if_neg (show l.n + 1 ≠ 3 by omega)
  rw [RunState.seeds, d.at he, d.l, S'.task, e, seedsAt, (octets_eq hb tr fit' o).2.2 n]
  simp only [cargoAt, Cargo.entry, Board.held, boardAt, (fields_first hb tr).2.2.2 n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ,
    List.getD_cons_zero, getD_idxOf _ _ (mem_olds.2 o)]
  rw [hb.audits, ← a]; exact congrArg _ (pieces_of_flatten b)
theorem fails_eq (u : j ∈ t.rounders) : D.fails j = (seedsAt l m j).anyM fun y =>
    gAt "seed" (seedInput t h j y) >>= fun s => pure (decide (s.read 0 192 ≠ (h.octets 0 j).getD y.1 [])) := by
  obtain ⟨e, he⟩ : ∃ e, h[0]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have he' : (h ++ [(l, m, v, r')])[0]? = some e := by rwa [List.getElem?_append_left (by omega)]
  have o := rounders_old u
  rw [RunState.fails, seeds_eq hb S three S' hl d u, d.at he', d.l, S'.task]
  obtain ⟨rfl, n, tr, fit', word, -, ev, -⟩ := S.each _ _ he
  obtain ⟨a, b⟩ := nonces_eq (word := word) hb tr fit' n
  have nonce : ((cargoAt e.1.task e).common.drop (64 * e.1.task.partyList.idxOf j)).take 64 = (e.2.1 j)[0]?.elim [] (·.2.headD []) := by
    rw [cargoAt, ev, a, piece_of_flatten b, getD_idxOf _ _ (mem_olds.2 o), atN]
    cases (e.2.1 j)[0]? <;> rfl
  have told (c) : (((cargoAt e.1.task e).entry e.1.task 1 j).drop (192 * c)).take 192 = (h.octets 0 j).getD c [] := by
    rw [RoundLog.octets, he, Option.elim_some, (octets_eq hb tr fit' o).1 n, ← piece_of_flatten ((octets_size hb tr fit' o).1 n)]
    simp only [cargoAt, Cargo.entry, Board.held, boardAt, (fields_first hb tr).1 n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ,
      List.getD_cons_zero, getD_idxOf _ _ (mem_olds.2 o)]
    rfl
  simp only [nonce, told, seedInput, he, Option.elim_some]
theorem passes_iff (hr : r = D.drawn) : D.Passes (fun j => MoulinMajority.unpack [(false, 40), (true, 40)] ((D.past.getD 3 {}).entry t 2 j))
    (fun j c => (((dithsAt X l m).lookup j).getD []).lookup c) ↔ Bounded X l h m r := by
  have he : (h ++ [(l, m, v, r')])[3]? = some (l, m, v, r') := three ▸ List.getElem?_concat_length
  have dy : D.dy = (typed t h).roundingSum t := (dy_eq hb S' d (by simp [three])).trans (funext fun n => by
    simp only [RoundLog.roundingSum, typed, List.getElem?_map, List.getElem?_append_left (show 2 < h.length by omega)])
  obtain ⟨rfl, n, tr, fit', -⟩ := S'.each _ _ he
  dsimp only at n tr fit'
  have told : fit G.point l.task.parties l.task.f (fun j => MoulinMajority.unpack [(false, 40), (true, 40)] ((D.past.getD 3 {}).entry l.task 2 j)) =
      fit G.point l.task.parties l.task.f fun j => (m j).toCoordinator := fit_congr fun j o => by
    rw [(told_eq hb tr fit' o).2 n, d.at he]
    simp only [cargoAt, Cargo.entry, Board.held, boardAt, (fields_first hb tr).2.2.2 n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons, List.getD_cons_succ,
      List.getD_cons_zero, n]
    rw [if_neg (by simp), getD_idxOf _ _ (mem_olds.2 o)]
    rfl
  unfold RunState.Passes Bounded RoundLog.audit
  simp only [d.l, S'.task, hb.signers, told, dy, hr]
theorem audit_rest (hr : r = D.drawn) {α : Type} {P : Prg α} {τ} {f : Unit → Prg α} (R : Rest X P τ (D.audit >>= f)) :
    (namesAt X l h m ≠ [] → Rest X P τ (found { blamed := (namesAt X l h m).map G.point })) ∧
    (namesAt X l h m = [] → (Bounded X l h m r → Rest X P τ (f ())) ∧ (¬ Bounded X l h m r → Rest X P τ (halt .fail)) ∧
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
end Refine.MoulinMajorityFull.Coordinator.Early
