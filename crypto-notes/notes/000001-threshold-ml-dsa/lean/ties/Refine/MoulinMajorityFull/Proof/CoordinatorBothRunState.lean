import Refine.MoulinMajorityFull.Proof.CoordinatorBothFirst
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyRunState
open Refine.MoulinMajorityFull.Coordinator.Early MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open Shared.Games
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteBlame.Road (imaged cleared)
open Refine.MoulinMajorityFull.Coordinator.Early (first took_two took_nu sixties_flatten rounders_old unpack_past sum_toFinset_sort)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G} {p : PreCommit G (PrepResult G)}
  {m : Party G → ByteBlame.Parts G}

abbrev Staged' (G : Setup) := Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G
def Flew (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (e : Staged' G) : Prop :=
  e.1.task = t ∧ e.1.n = h.length ∧ e.1.attempts = 0 ∧ Fitted e.1 e.2.1 ∧
    ∃ word, WordFits e.1 word ∧ e.2.2.1 = viewOf e.1 h e.2.1 word ∧ e.2.2.2 = (Early.took X e.1 e.2.2.1).2.1
structure Stood (X : Tables) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (l : Link G) (p : PreCommit G (PrepResult G)) : Prop where
  (task : l.task = t) (party : l.party = i) (n : l.n = h.length) (attempts : l.attempts = 0) (start : l.start = 0) (parts' : l.parts = parts)
  (live : l.live = 0) (taken : l.taken = 0)
  (nu : 2 ≤ h.length → l.ditherSalt ≠ []) (sid : ∀ e ∈ h.head?, l.sid = X.hashed "rid" (parts ++ sixties e.2.2.1.common))
  (each : ∀ n e, h[n]? = some e → Flew X t (h.take n) e) (flow : p = (t.plan.party t i).after (gots h))
theorem Stood.at (S : Stood X t i parts h l p) {n e} (he : h[n]? = some e) : e.1.task = t ∧ e.1.n = n ∧ e.1.attempts = 0 ∧ Fitted e.1 e.2.1 ∧
    ∃ word, WordFits e.1 word ∧ e.2.2.1 = viewOf e.1 (h.take n) e.2.1 word ∧ e.2.2.2 = (Early.took X e.1 e.2.2.1).2.1 := by
  obtain ⟨a, b, c⟩ := S.each n e he
  exact ⟨a, by rw [b, List.length_take, min_eq_left (List.getElem?_eq_some_iff.1 he).1.le], c⟩
theorem stood (hb : Packed t) (c : Chronicle X (Early.first t i parts) h l p) : Stood X t i parts h l p := by
  induction c with
  | start => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, (PartySteps.after_nil _).symm⟩
  | @step h l s k m word l' r x _ fit' wf ev S =>
    obtain ⟨rfl, rfl⟩ := took_two ev
    obtain rfl := S.task
    refine ⟨rfl, S.party, by rw [List.length_append, ← S.n]; rfl, S.attempts, S.start, S.parts', S.live, S.taken, fun two => ?_, fun e he => ?_, fun n e he => ?_, ?_⟩
    · rw [took_nu]
      split_ifs with e
      · have c := Road.cut_formed (l' := l) (given := (typed l.task h).gives l.task (l.n + 1) (bodies l.task m)) hb.batch fit' wf rfl rfl
        have := (Linking.Keep.cut_parts c).1
        rw [Link.fields, if_pos S.attempts, show l.n = 1 by omega] at this
        rw [viewOf, c]; exact Linking.Keep.word_second this hb.batch.old.tries
      · exact S.nu (by have := S.n; simp at two; omega)
    · rcases h with _ | ⟨e', h⟩
      · cases he
        obtain ⟨a, b⟩ := nonces_eq (word := word) (given := (typed l.task []).gives l.task (l.n + 1) (bodies l.task m)) hb S.attempts fit' S.n
        rw [← S.parts', took_sid, if_pos (show l.n = 0 from S.n), viewOf, List.map_congr_left fun j u => bytes_first hb S.attempts fit' S.n wf (mem_olds.1 u), a, sixties_flatten b]
      · cases he
        rw [took_sid, if_neg (by rw [S.n]; simp)]; exact S.sid _ rfl
    · rcases lt_or_ge n h.length with lt | ge
      · rw [List.getElem?_append_left lt] at he; rw [List.take_append_of_le_length lt.le]; exact S.each n e he
      · obtain rfl : n = h.length := by have := (List.getElem?_eq_some_iff.1 he).1; simp at this; omega
        rw [List.getElem?_concat_length] at he; cases he
        rw [List.take_left']; exacts [⟨rfl, S.n, S.attempts, fit', word, wf, rfl, rfl⟩, rfl]
    · rw [Road.gots_append, PartySteps.after_append, ← S.flow, PartySteps.after_fly_cons, PartySteps.after_nil]

def cargoAt (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (e : Staged' G) : Cargo := ⟨e.2.2.1.common, (boardAt t h e.1 []).held t e.2.1⟩
def pastOf (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) : List Cargo := h.zipIdx.map fun x => cargoAt t (h.take x.2) x.1
theorem map_prefix {β : Type} (f : ByteBlame.RoundLog G → Staged' G → ℕ → β) (e) : ((h ++ [e]).zipIdx.map fun x => f ((h ++ [e]).take x.2) x.1 x.2) =
    (h.zipIdx.map fun x => f (h.take x.2) x.1 x.2) ++ [f h e h.length] := by
  rw [List.zipIdx_append, List.map_append]
  congr 1
  · exact List.map_congr_left fun x u => by rw [List.take_append_of_le_length (by simpa using (List.snd_lt_of_mem_zipIdx u).le)]
  · simp
structure Desks (t : MoulinMajority.Task G) (key : KeyInfo) (nu dr : Bytes) (h : ByteBlame.RoundLog G) (l : Link G) (D : RunState G) : Prop where
  (l : D.l = l) (key : D.key = key) (nu : D.nu = nu) (dr : D.dr = dr) (past : D.past = pastOf t h) (due : D.due = none)
  (drawn : D.drawn = drawnAt h) (kept : D.kept = false)
variable {key : KeyInfo} {nu dr : Bytes} {D : RunState G}
theorem Desks.at (d : Desks t key nu dr h l D) {n e} (he : h[n]? = some e) : D.past.getD n {} = cargoAt t (h.take n) e := by
  rw [d.past, List.getD_eq_getElem?_getD, pastOf, List.getElem?_map, List.getElem?_zipIdx, he, zero_add]; rfl
variable (hb : Packed t) (S : Stood X t i parts h l p) (d : Desks t key nu dr h l D)
include hb S d
theorem dy_eq (three : 3 ≤ h.length) : D.dy = (typed t h).roundingSum t := by
  obtain ⟨e, he⟩ : ∃ e, h[2]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨rfl, n, tr, fit', -⟩ := S.at he
  funext k
  have F := (fields_at hb tr).2.2.1 n
  rw [RunState.dy, d.at he, d.l, S.task, RoundLog.roundingSum, typed, List.getElem?_map, he]
  simp only [cargoAt, Board.held, boardAt, F, n, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil, Bool.not_false, if_true, List.map_cons,
    List.getD_cons_succ, List.getD_cons_zero, Option.map_some, Option.elim_some, zero_add]
  rw [if_pos (by simp), List.getD_cons_zero, Byte.unpack_pack, sum_congr rfl fun j u => by rw [told_three hb tr fit' (rounders_old u) n]]
  have sum (L : List (Party G)) (f : Party G → Vals) : ((L.map f).sum k).2 = (L.map fun j => (f j k).2).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl
  rw [← sum_toFinset_sort, cut]
  dsimp only
  split_ifs with c
  · exact sum _ _
  · rw [Road.span_one] at c
    exact (List.sum_eq_zero fun x u => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; exact unpack_past _ _ (not_lt.1 c)).symm
theorem nx_eq (six : 6 ≤ h.length) {τ g} (a : τ < t.attempts) (b : g < 2816) : D.nx τ g = (typed t h).read t 6 ((typed t h).rounds[5]?.elim (fun _ => {}) (·.1))
    (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t) := by
  obtain ⟨e, he⟩ : ∃ e, h[5]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨et, n, tr, -⟩ := S.at he
  obtain ⟨c, kc⟩ := hb.c
  have s : g % 256 / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul c).2 (by omega)
  have j : polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t < openedIn t (e.1.n + 1) := by
    have := Nat.mul_le_mul_left (polysPerUnit t) (show 11 * τ + g / 256 + 1 ≤ 11 * t.attempts by omega)
    have := Nat.mod_lt (g % 256) c
    have : polysPerUnit t * (11 * t.attempts) = polysPerVector t := by unfold polysPerVector; ring
    rw [n, Nat.mul_succ] at *; simp only [openedIn, Packed.ahead]; simp; omega
  have held : ((cargoAt t (h.take 5) e).held.getD 0 []).getD 0 [] = MoulinMajority.pack [(false, t.slots * openedIn t 6)]
      (ofP fun x => (boardAt t (h.take 5) e.1 []).read t e.2.1 (x / t.slots) (x % t.slots)) := by
    have F : (boardAt t (h.take 5) e.1 []).fields = [.packed 6] := (fields_at (et ▸ hb) tr).2.2.2.2.1 n
    rw [cargoAt, Board.held, F]; rfl
  rw [RunState.nx, d.at he, d.l, S.task, held]
  generalize polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t = x, g % 256 / polysPerUnit t = y at s j ⊢
  rw [unpack_at _ ((Nat.add_lt_add_left s _).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by rwa [n] at j))), Nat.mul_add_mod, Nat.mod_eq_of_lt s,
    Nat.mul_add_div hb.k, Nat.div_eq_of_lt s, add_zero, read_eq hb (by omega) (by omega) (by simp; omega) j s, n]
  simp only [RoundLog.read, typed, List.getElem?_map, he, List.getElem?_take_of_lt (show 1 < 5 by omega), List.getElem?_take_of_lt (show 2 < 5 by omega)]
  rfl
omit hb S d
def boardWord (X : Tables) (key : KeyInfo) (nu dr : Bytes) (l : Link G) (h : ByteBlame.RoundLog G) : Bytes :=
  if l.n = 1 then nu else if l.n = 2 then dr else if l.n = 6 then imaged l h {} (X.ora (.a key.rho))
  else if l.n = 10 then MoulinMajority.pack [(false, l.task.slots * openedIn l.task 11)] 0 else []
def gameWord (X : Tables) (key : KeyInfo) (nu dr : Bytes) (l : Link G) (h : ByteBlame.RoundLog G) (m : Party G → ByteBlame.Parts G) : Bytes :=
  if l.n = 1 then nu else if l.n = 2 then dr else if l.n = 6 then imaged l h {} (X.ora (.a key.rho)) else cleared l h m
theorem words_fit (hb : Packed l.task) (tr : l.attempts = 0) (a : nu.length = 64) (b : dr.length = 64) :
    WordFits l (boardWord X key nu dr l h) ∧ WordFits l (gameWord X key nu dr l h m) := by
  have fs := Road.batch_fields hb.batch tr
  refine ⟨⟨fun n e => ?_, fun n e => ?_, fun n e => ?_⟩, fun n e => ?_, fun n e => ?_, fun n e => ?_⟩
  any_goals (obtain ⟨rfl, u | u⟩ := fs _ e <;> simp [boardWord, gameWord, u, a, b]; done)
  all_goals obtain ⟨rfl, u⟩ := fs _ e
  all_goals try rw [if_neg hb.ok.packed] at u
  all_goals exact ⟨_, by simp only [boardWord, gameWord, u]; rfl⟩
theorem pack_ofP {n : ℕ} {f g : ℕ → Moulin.Fp} (e : ∀ x < n, f x = g x) : MoulinMajority.pack [(false, n)] (ofP f) = MoulinMajority.pack [(false, n)] (ofP g) :=
  Byte.pack_congr _ _ _ (fun x hx => e x (by rwa [Road.span_one] at hx)) fun _ _ => rfl
theorem pack_ofQ {n : ℕ} {f g : ℕ → Fq} (e : ∀ x < n, f x = g x) : MoulinMajority.pack [(true, n)] (ofQ f) = MoulinMajority.pack [(true, n)] (ofQ g) :=
  Byte.pack_congr _ _ _ (fun _ _ => rfl) fun x hx => e x (by rwa [Road.span_one] at hx)
theorem speaks (hb : Packed l.task) (tr : l.attempts = 0) (len : l.n = h.length) :
    Speaks (boardAt l.task h l (boardWord X key nu dr l h)) l.task m (gameWord X key nu dr l h m) := fun f e => by
  have u := Road.batch_fields hb.batch tr f e
  have same (c : l.n = 1 ∨ l.n = 2 ∨ l.n = 6) : gameWord X key nu dr l h m = boardWord X key nu dr l h := by
    unfold gameWord boardWord; split_ifs <;> first | rfl | omega
  cases f with
  | word n => exact same (u.2.imp_right .inl)
  | image n => exact same (.inr (.inr (u.2.trans (if_neg hb.ok.packed))))
  | clear n =>
    obtain ⟨rfl, u⟩ := u
    show gameWord X key nu dr l h m = MoulinMajority.pack [(false, l.task.slots * openedIn l.task 11)]
      (ofP fun x => (boardAt l.task h l (boardWord X key nu dr l h)).read l.task m (x / l.task.slots) (x % l.task.slots))
    rw [gameWord, if_neg (by omega), if_neg (by omega), if_neg (by omega), cleared, RoundLog.clear]
    refine pack_ofP fun x hx => ?_
    have := @read_eq G l.task h l m (boardWord X key nu dr l h) hb (by omega) (by omega) (by omega) (x / l.task.slots) (x % l.task.slots)
      (by rw [u]; exact (Nat.div_lt_iff_lt_mul hb.k).2 (by rwa [mul_comm] at hx)) (Nat.mod_lt _ hb.k)
    rw [this, u]
  | _ => trivial
theorem computes_boarding (hb : Packed t) (S : Stood X t i parts h l p) (d : Desks t key nu dr h l D) :
    Computes X D.boarding (boardAt t h l (boardWord X key nu dr l h)) := by
  have k := hb.ok.packed
  have : Computes X D.word (boardWord X key nu dr l h) := by
    unfold RunState.word boardWord
    simp only [d.l, S.attempts, ne_eq, not_true_eq_false, if_false, d.nu, d.dr, S.task, k, not_false_eq_true, if_true]
    split_ifs with a b c
    · exact computes_pure _
    · exact computes_pure _
    · have six : 6 ≤ h.length := by rw [← S.n]; omega
      have e : imaged l h {} (X.ora (.a key.rho)) = MoulinMajority.pack [(true, 1536 * t.attempts)] (ofQ fun k => nth (imageOf (X.ora (.a key.rho))
          (after (2816 * candidateOf t D.drawn (k / 1536)) D.dy) + Common.image (X.ora (.a key.rho)) (rounded t (D.nx (k / 1536)) 0)) (k % 1536)) := by
        rw [imaged, S.task, if_pos k, RoundLog.word]
        refine pack_ofQ fun x hx => ?_
        have lt : x / 1536 < t.attempts := Nat.div_lt_of_lt_mul hx
        have dr : (typed t h).rounds[2]?.elim {} (·.2.broadcast) = D.drawn := by
          rw [typed, List.getElem?_map, d.drawn, drawnAt]; cases h[2]? <;> rfl
        have b : both (D.nx (x / 1536)) = both fun g => (typed t h).read t 6 ((typed t h).rounds[5]?.elim (fun _ => {}) (·.1))
            (polysPerUnit t * (11 * (x / 1536) + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t) :=
          Prod.ext (funext fun g => nx_eq hb S d six lt (by have := g.2; omega)) (funext fun g => nx_eq hb S d six lt (by have := g.2; omega))
        rw [dr, dy_eq hb S d (by omega)]
        simp only [rounded, b]
      rw [e, d.key]
      exact Computes.map (fun A : Mat => MoulinMajority.pack [(true, 1536 * t.attempts)] (ofQ fun k => nth (imageOf A (after (2816 * candidateOf t D.drawn (k / 1536)) D.dy) +
        Common.image A (rounded t (D.nx (k / 1536)) 0)) (k % 1536))) (computes_ora (.a key.rho))
    all_goals exact computes_pure _
  have u := this.map (boardAt t h l)
  rw [RunState.boarding]
  convert u using 2
  funext w
  have sums (c : ¬ (l.n < 2 ∨ 10 < l.n)) : ((D.past.getD 1 {}).held.getD 0 []).getD 0 [] = h[1]?.elim [] fun e => coverSums t e.2.1 := by
    obtain ⟨e, he⟩ : ∃ e, h[1]? = some e := ⟨_, List.getElem?_eq_getElem (by rw [← S.n]; omega)⟩
    obtain ⟨et, n, tr, -⟩ := S.at he
    have F : (boardAt t (h.take 1) e.1 []).fields = [.packed 2, .octets t.partyList, .word 64] := et ▸ (fields_at (et ▸ hb) tr).2.1 n
    rw [d.at he, he, cargoAt, Board.held, F]; rfl
  simp only [d.l, S.attempts, S.start, S.task, k, d.kept, d.drawn, boardAt, false_or, if_false, Bool.false_eq_true, false_and, true_and, ne_eq, not_true,
    Nat.sub_zero, add_zero, decide_false]
  split_ifs with c
  exacts [rfl, by rw [sums c]]
end Refine.MoulinMajorityFull.Coordinator.Both
