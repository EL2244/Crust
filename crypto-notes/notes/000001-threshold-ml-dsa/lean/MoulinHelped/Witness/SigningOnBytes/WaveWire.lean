import MoulinHelped.Witness.OnBytes.RunBytesCore
import MoulinHelped.Witness.OnBytes.RunWalkAll
import MoulinHelped.Witness.SigningOnBytes.Reply
import MoulinHelped.Witness.SigningOnBytes.Wave
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteMove.Run.Walk MoulinHelped.ByteMove.Run.OnBytes
open MoulinHelped.Approvals (Path Does hashOf pubs)
open MoulinHelped.ByteBlame.Road (reply_eq testing viewing auditing stepping primed after' isList)
open MoulinHelped.Witness (servedW loggedW settle_servedW loggedW_runs)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h} {w : Wires Tri} {s : σ} {t : Task Tri}

structure WLink (t : Task Tri) (j : Sit) (e n : ℕ) (l : Link Tri) : Prop where
  (seat : l.party = j) (task : l.task = t) (tries : l.attempts = 1) (start : l.start = 19) (n' : l.n = 19 + n) (at' : l.runBelow = .inr e)
  (live : 3 ≤ n → l.live = 1) (taken : n = 5 → l.taken = 1) (short : l.fast = false)
theorem WLink.fields {j e n l} (W : WLink t j e n l) (u : n ≤ 5) : l.fields = wf t n := by
  rw [Link.fields, if_neg (by rw [W.tries]; decide), W.short, if_neg Bool.false_ne_true, W.n', W.start, W.task, W.tries, Nat.add_sub_cancel_left, wf]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rfl, rfl, rfl, by rw [W.live le_rfl]; rfl, by rw [W.live (by omega)]; rfl, by rw [W.taken rfl]; rfl]
theorem wf_last {l : Link Tri} {j e n} (k : Script.Kind t) (W : WLink t j e n l) (u : n ≤ 5) : Last l = decide (n = 5) := by
  have := k.olds l.party
  rw [Last, W.fields u]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wf, onlineRounds, this, W.tries]
theorem small (rid m : Bytes) (hr : rid.length = 64) (hm : m.length < 2 ^ 100) :
    decodeParts (encode [rid, counted [0], m, [2]]) = some [rid, counted [0], m, [2]] := decode_encode _ <| by
  have big : 2 ^ 101 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  refine (encode_length_le _ fun p u => ?_).trans_lt ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl <;> refine lt_trans ?_ big
    exacts [by omega, by decide, by omega, by decide]
  · have : (counted [0]).length = 2 := rfl
    have two : ([2] : Bytes).length = 1 := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, this, two]
    have h1 : 256 + 64 + (256 + 2 + (256 + m.length + (256 + 1 + 0))) < 2 ^ 101 := by clear big; omega
    exact h1.trans big
theorem wave_opens (k : Script.Kind t) {c l e m b z j} (hl : w.links[c]? = some l) (ha : l.runBelow = .inr e) (hr : l.sid.length = 64) (hm : m.length < 2 ^ 100)
    (seat : l.party = j) (task : l.task = t) (n19 : l.n = 19) (t0 : l.attempts = 0) (d : Does o (.online (.sign e [0] m)) (L.core s) (.sent b) z) :
    ∃ y l' s', L.Makes (.sign c (encode [l.sid, counted [0], m, [2]])) (w, s) (some y) ({ w with links := w.links ++ [l'] }, s') ∧ L.core s' = z ∧
      WLink t j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen := by
  suffices Can L.toLow (act kit (.sign c (encode [l.sid, counted [0], m, [2]]))) w s fun _ w' s' => ∃ l', w' = { w with links := w.links ++ [l'] } ∧
      L.core s' = z ∧ WLink t j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen from
    let ⟨y, _, s', p, l', a, c⟩ := this; ⟨y, l', s', a ▸ p, c⟩
  refine can_get ?_
  rw [hl]; dsimp only
  rw [small _ _ hr hm, ha]; dsimp only
  refine can_need ⟨rfl, by decide, Or.inr rfl, t0, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩ (can_down (L.seen s) ?_)
  refine can_calm0 (calm_hash _ _) fun dg s₂ c₂ _ _ => ?_
  obtain ⟨s₁, a₁, c₁, -⟩ := L.wave _ _ _ _ _ _ (c₂.symm ▸ d)
  rw [if_neg (by decide)]
  refine can_down a₁ (can_set (can_put2 _ _ _ fun _ b' op s₃ c₃ _ v => ?_))
  obtain ⟨rfl, rfl, -⟩ := v b rfl
  let l₁ : Link Tri := { l with
    runBelow := .inr (stepsOf (L.core s)).length, digest := dg, start := l.n, attempts := (counted [0]).tail.length, live := 0, picks := [], fast := decide ((2 : Fin 256) = 1) }
  have W : WLink t j (L.core s).2.runs.length 0 l₁ := ⟨seat, task, rfl, n19, n19, by simp [l₁, stepsOf], nofun, nofun, rfl⟩
  exact ⟨{ l₁ with last := b', isOpen := !Last l₁ }, congrArg (fun x => { w with links := x }) (set_last ..), c₃.trans c₁,
    ⟨W.1, W.2, W.3, W.4, W.5, W.6, W.7, W.8, W.9⟩, rfl, (congrArg (!·) (wf_last k W (by omega))).trans rfl⟩
def wmove (t : Task Tri) (B : ℕ → Sit → Message Tri) (c n : ℕ) (j : Sit) : ByteMove Tri :=
  .reply c (commonOf t (wf t n) (B n) fun _ => zeros 64) (privateOf t (wf t n) (B n) (fun _ _ => []) j)
theorem wave_reply (k : Script.Kind t) {B : ℕ → Sit → Message Tri} {c j e n l} {Q : GameState Tri → Prop} (u : n < 5) (hl : w.links[c]? = some l)
    (W : WLink t j e n l) (op : l.isOpen) (last : l.last = B n j)
    (tk : n = 4 → ∃ y, MoulinMajority.fit Tri.point t.parties t.f (listOf t (wf t 4) (B 4)) = some y ∧ (y 0 0).1 = 1)
    (step : ∀ (l' : Link Tri) s₁ (r : Broadcast Tri), l'.runBelow = .inr e → l'.fast = false → L.core s₁ = L.core s → r.list = listOf t (wf t n) (B n) → ∃ s₂,
      L.act (.step l' r ⟨fun _ => none, handOf t (wf t n) (B n) j, ∅⟩) s₁ (.sent (B (n + 1) j)) s₂ ∧ Q (L.core s₂) ∧
      (L.core s₂).2.runs.length = (L.core s).2.runs.length ∧ (L.core s₂).2.stored = (L.core s).2.stored ∧ ∃ x ∈ (stepsOf (L.core s₂))[e]?,
        if n + 1 = 3 then ∃ y, x = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, x ≠ .testValue y) :
    ∃ y l' s', L.Makes (wmove t B c n j) (w, s) (some y) ({ w with links := w.links.set c l' }, s') ∧ Q (L.core s') ∧ WLink t j e (n + 1) l' ∧
      l'.last = B (n + 1) j ∧ l'.isOpen = decide (n + 1 ≠ 5) ∧ (n + 1 = 5 → y = pack [(true, 1280)] (B 5 j).toCoordinator) := by
  obtain rfl := W.seat
  let ν : Sit → Bytes := fun _ => zeros 64
  let ct : Sit → Sit → Bytes := fun _ _ => []
  set F := wf t n with hF
  have plain : ∀ f ∈ F, f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a' := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [hF, wf, onlineRounds]
  set x := cutOf t F (B n) ν ct l.party with hx
  set common := commonOf t F (B n) ν
  have cut : l.cut common (privateOf t F (B n) ct l.party) = some x :=
    cut_eq W.task (W.fields u.le) (fun _ => by simp [ν, zeros]) fun a a' i m _ => ((plain _ m).2 _ _ rfl).elim
  let Post (y : Bytes) (w' : Wires Tri) (s' : σ) : Prop := ∃ l', w' = { w with links := w.links.set c l' } ∧ Q (L.core s') ∧
    WLink t l.party e (n + 1) l' ∧ l'.last = B (n + 1) l.party ∧ l'.isOpen = decide (n + 1 ≠ 5) ∧ (n + 1 = 5 → y = pack [(true, 1280)] (B 5 l.party).toCoordinator)
  suffices Can L.toLow (act kit (.reply c common (privateOf t F (B n) ct l.party))) w s Post from
    let ⟨y, w', s', p, l', a, q⟩ := this; ⟨y, l', s', a ▸ p, q⟩
  let w₀ : Wires Tri := { w with links := w.links.set c { l with isOpen := false } }
  have test (s₁) (cs : L.core s₁ = L.core s) : Can L.toLow (Road.testing kit c x w common l) w₀ s₁ Post := by
    unfold Road.testing
    refine can_calm0 (calm_spoiled l) fun bad s₂ c₂ _ eb => ?_
    subst eb
    rw [if_neg (by rw [W.n']; omega)]
    show Can L.toLow (viewing kit c x w common ∅ l l.sid) w₀ s₂ Post
    rw [Road.viewing_none (h := .inl W.short)]
    unfold Road.sealing
    refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ _ _ => ?_
    dsimp only
    rw [if_neg (by rw [W.n']; omega)]
    set l₁ : Link Tri := { l with sid := l.sid, n := l.n + 1, digest := dg }
    show Can L.toLow (auditing l.task c x w common ∅ none l.sid l₁) w₀ s₄ Post
    rw [auditing, if_neg (by simp only [l₁, W.n']; omega)]
    show Can L.toLow (stepping l.task c x w common ∅ none l₁ 0) w₀ s₄ Post
    have r : l₁.common x w 0 common = heard t F (B n) ν l.sid none :=
      heard_eq (first := none) W.task rfl ⟨by simp only [l₁, W.n']; omega, fun m => (plain _ m).1 rfl⟩ k.k
    have hd : (primed x w common l₁ 0).received x = handOf t F (B n) l.party :=
      handed_eq (l := primed x w common l₁ 0) (F := F) (b := B n) (ν := ν) (ct := ct) W.task last k.k
    obtain ⟨s₅, a, q, ln, rc, st, hst, gv⟩ := step (primed x w common l₁ 0) s₄ (heard t F (B n) ν l.sid none) W.at' W.short (c₄.trans (c₂.trans cs)) rfl
    have no : ¬ ((primed x w common l₁ 0).n = 19 ∧ (primed x w common l₁ 0).attempts = 0 ∧ (primed x w common l₁ 0).task.attempts ≠ 0) :=
      fun u => absurd (W.tries.symm.trans u.2.1) (by decide)
    unfold stepping
    dsimp only
    rw [Road.owing_none _ no (.inl W.short), pure_bind]
    unfold Road.stepped
    simp only [Road.deposits_none no]
    rw [r, hd, marked]
    refine can_down (L.seen s₄) (can_down a (can_down (L.seen s₅) ?_))
    dsimp only
    rw [if_neg (by simp [pubs, rc, c₄, c₂, cs]), after'_plain (W.task ▸ k.k)]
    have at₁ : (if (stepsOf (L.core s₄)).length < (stepsOf (L.core s₅)).length then Sum.inr (stepsOf (L.core s₄)).length
        else (primed x w common l₁ 0).runBelow) = .inr e := (if_neg (by simp [stepsOf, ln, c₄, c₂, cs])).trans W.at'
    have lv : 3 ≤ n + 1 → (plainAfter l.task (primed x w common l₁ 0) (heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅))).live = 1 := by
      intro v
      simp only [plainAfter, at₁, Sum.getRight?_inr, Option.bind_some, Option.mem_def.1 hst]
      split_ifs at gv with c3
      · obtain ⟨y, rfl, e⟩ := gv; exact e
      · cases st <;> first | exact W.live (by omega) | exact (gv _ rfl).elim
    have W' : WLink t l.party e (n + 1) (plainAfter l.task (primed x w common l₁ 0) (heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅))) := by
      refine ⟨rfl, W.task, W.tries, W.start, congrArg (· + 1) W.n', at₁, lv, fun v => ?_, W.short⟩
      obtain rfl : n = 4 := by omega
      obtain ⟨y, a, b⟩ := tk rfl
      have := lv (by omega)
      simp only [plainAfter] at this ⊢
      rw [this, W.task, show (heard t F (B 4) ν l.sid none).list = listOf t (wf t 4) (B 4) from rfl, a]
      simp [b]
    generalize plainAfter l.task (primed x w common l₁ 0) (heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅)) = l₂ at W' ⊢
    refine can_put2 _ _ _ fun y b op' s₆ c₆ _ v => ?_
    obtain ⟨rfl, rfl, rd⟩ := v _ rfl
    refine ⟨{ l₂ with last := B (n + 1) l.party, isOpen := !Last l₂ }, congrArg (fun x => { w with links := x }) (List.set_set ..), c₆ ▸ q, ⟨W'.1, W'.2, W'.3, W'.4, W'.5, W'.6, W'.7, W'.8, W'.9⟩, rfl,
      (congrArg (!·) (wf_last k W' u)).trans (by simp), fun v => ?_⟩
    obtain rfl : n = 4 := by omega
    exact rd.2 _ _ (W'.fields le_rfl) (k.olds _)
  refine can_get ?_
  rw [hl]
  dsimp only
  rw [reply_eq]
  refine can_get (can_need op (can_modify ?_))
  rw [cut]
  dsimp only [Option.elim]
  rcases ey : x.listed l.party with _ | y
  · exact test s rfl
  have own : Calm L.toLow 0 (l.entry l.last y.1) fun v _ => v = y.2 := by
    rw [hx, listed_eq] at ey
    obtain ⟨g, m, rfl⟩ := Option.map_eq_some_iff.1 ey
    have m' := (plain _ (List.mem_of_find?_eq_some m)).1
    have m := List.find?_some m
    have m := (of_decide_eq_true m).1
    cases g <;> simp [isList] at m m' <;> exact calm_pure fun _ => by simp [bytesAt, last, W.task]
  exact can_calm0 own fun v s₁ c₁ _ e => can_need e.symm (test s₁ c₁)

variable {own : Sit → OutputShares} {q₀} (V : Wv o t own q₀) (no : ℕ) (past : List (Broadcast Tri))
def WRun (z : GameState Tri) (j : Sit) (e n : ℕ) : Prop := ∃ x ∈ z.2.runs[e]?, x.party = j ∧ x.own = (no, own j) ∧ x.transcript.task = t ∧ x.transcript.past.drop n = past ∧
  x.log.map (·.2) = ((List.range (n + 1)).map (V.B · j)).reverse ∧ ∃ m k, V.q n j = .send m k ∧ x.wait = some k ∧ x.log.head? = some (m, V.B n j)
def WKeeps (e : ℕ) (z z' : GameState Tri) : Prop := z'.1 = z.1 ∧ z'.2.stored = z.2.stored ∧ z'.2.reports = z.2.reports ∧ z'.2.sessions = z.2.sessions ∧
  z.2.tags ⊆ z'.2.tags ∧ z'.2.runs.length = z.2.runs.length ∧ ∀ e' ≠ e, z'.2.runs[e']? = z.2.runs[e']?
variable {V no past}
theorem wave_next {z j e n} {r : Broadcast Tri} (u : n < 5) (R : WRun V no past z j e n) (hr : r.list = listOf t (wf t n) (V.B n)) :
    ∃ z', Sup o ((StepCall.next e r ⟨fun _ => none, handOf t (wf t n) (V.B n) j, ∅⟩).answer z) (.sent (V.B (n + 1) j), z') ∧ WKeeps e z z' ∧
      WRun V no past z' j e (n + 1) ∧ ∃ x ∈ (stepsOf z')[e]?,
        if n + 1 = 3 then ∃ y, x = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, x ≠ .testValue y := by
  obtain ⟨w, s⟩ := z
  obtain ⟨x, hx, x1, x2, x3, x4, x5, m, k, qm, xw, xl⟩ := R
  obtain ⟨t2, sv⟩ := V.late n u j m k qm r hr
  obtain ⟨f, k₂, e₂, bd, gv⟩ := V.flies (n + 1) u j
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have hk := heard_ok x r ⟨fun _ => none, handOf t (wf t n) (V.B n) j, ∅⟩ xw xl (by rw [x1]; exact t2) rfl
  let a' : OnlineRun Tri := { x with wait := none, transcript := ⟨x.transcript.task, r :: x.transcript.past⟩ }
  let s₁ : State Tri := { s with runs := s.runs.set e a' }
  have h₁ : s₁.runs[e]? = some a' := List.getElem?_set_self lt
  have bd' : f.body a'.own.2 = V.B (n + 1) j := (congrArg (fun y : ℕ × OutputShares => f.body y.2) x2).trans bd
  have h₂ : (flown s₁ e a' f k₂).runs[e]? = some (a'.send f (f.body a'.own.2) k₂ s₁.tags).1 := List.getElem?_set_self (by simpa [s₁] using lt)
  refine ⟨(w, flown s₁ e a' f k₂), ?_, ⟨rfl, rfl, rfl, rfl, fun y m => ?_, by simp [flown, s₁], fun e' ne => ?_⟩,
    ⟨_, h₂, x1, x2, x3, x4, ?_, f, k₂, e₂, rfl, congrArg (fun y => some (f, y)) bd'⟩, f.step, by simp [stepsOf, h₂, Run.send], gv⟩
  · simp only [StepCall.answer, Option.mem_def.1 hx, hk]
    refine OnBytes.sup_map (fun r : Response Tri × State Tri => (r.1, w, r.2)) (a := (_, _)) ?_
    unfold Sup
    rw [Sum.elim_inr, settle_servedW o e a' _ _ h₁, sv, V.asks (n + 1) u, e₂, ← bd']
    exact sup_eq (Witness.late_fly o _ e a' h₁ f k₂)
  · simp only [flown, Run.send]; split_ifs; exacts [List.mem_cons_of_mem _ m, m]
  · simp only [flown, s₁]; rw [List.getElem?_set_ne ne.symm, List.getElem?_set_ne ne.symm]
  · rw [List.range_succ, List.map_append, List.reverse_append, ← x5]; exact congrArg (· :: _) bd'
end MoulinHelped.ByteMove.Run.Sign
