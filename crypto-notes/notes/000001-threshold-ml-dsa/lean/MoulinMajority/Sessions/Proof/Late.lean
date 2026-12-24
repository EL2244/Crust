import MoulinMajority.Sessions.Proof.Rel
open Common.Hop Common.Threshold MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
open Common hiding put put_self put_ne
open MoulinMajority.Approvals (Does)
open scoped ENNReal
variable {G : Setup} {V β O Q : Type} {R : Q → Type} {Y : Type} {D : Form G V Y} {g : Fix G} {did did' : MoulinMajority.Party G → Request (types G V) → Prop} {a : ℕ}
  {recs : Shares G} {mem : MoulinMajority.Party G → ℕ → Memory G} {I : Ideal G} {B : Books D} {z z' : GameState G} {i : MoulinMajority.Party G} {n : ℕ} {t : Task G}
  {root : Root G}

def Sim (L : PMF ((Out G × Memory G) × Ideal G)) (R : PMF ((Out G × Books D) × GameState G)) (P : Memory G → Ideal G → Books D → GameState G → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ y m I B z, P m I B z → F ((y, m), I) ≤ F' ((y, B), z)) → avg L F ≤ avg R F'
theorem sim_pure {L R} {P : Memory G → Ideal G → Books D → GameState G → Prop} {y m} (l : L = .pure ((y, m), I)) (r : R = .pure ((y, B), z))
    (h : P m I B z) : Sim L R P := fun F F' u => by rw [l, r, avg_pure, avg_pure]; exact u _ _ _ _ _ h
abbrev Now (did : MoulinMajority.Party G → Request (types G V) → Prop) (a : ℕ) (recs : Shares G) (mem : MoulinMajority.Party G → ℕ → Memory G) (i : MoulinMajority.Party G) (n : ℕ) :
    Memory G → Ideal G → Books D → GameState G → Prop := fun m I B z => Rel did a recs (update mem i (update (mem i) n m)) I B z
theorem sim_idle (h : Rel did a recs mem I B z) : Sim (lefts g i n (idle (mem i n)) I) (rights g (pure ((.quiet, 0), B)) z)
    (Now did a recs mem i n) := sim_pure rfl rfl (by rwa [Now, update_eq_self, update_eq_self])
theorem took_cases {x : Run G O O Q R β} {k m b} (w : x.wait = some k) (hd : x.log.head? = some (m, b)) (r handed ok) :
    (∃ y, took x r handed ok = some (.inl y) ∧ sent (y, 0) = false) ∨
      took x r handed ok = some (.inr (k r (if m.spread then handed false else r.list))) := by
  simp only [took, w, hd]
  generalize (if m.spread then handed false else r.list) = l
  split_ifs
  · exact .inl ⟨_, rfl, rfl⟩
  cases ((m.echo.erase x.party).filter fun j => ok j (l j) = false).min
  exacts [.inr rfl, .inl ⟨_, rfl, rfl⟩]
theorem Tagged.sub {late past d old new y made} (h : Tagged g n t i late past d old new y made) : old ⊆ new := by
  rcases h with ⟨rfl, -⟩ | ⟨_, -, rfl, -⟩
  exacts [List.Subset.refl _, List.subset_cons_self _ _]
theorem Tagged.logged {late past old y made} (h : Tagged g n t i late past (up root ⟨if late then t.afterCommit else t, past⟩) old
    (if late then z.2.tags else z.1.tags) y made) (e : B.nonces.lookup (n, t) = some root) : ∀ x ∈ made, Logged B z x := by
  rcases h with ⟨-, -, rfl⟩ | ⟨b, -, u, -, rfl⟩
  · nofun
  intro x m
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 m)
  exact fun _ => ⟨root, e, (i, _, b.entry), by rw [u]; exact .head _, rfl, rfl, rfl⟩
theorem Rel.passing (h : Rel did a recs mem I B z) (e : B.nonces.lookup (n, t) = some root) {late past j v y} (hj : j ∉ G.corrupt)
    (u : passes g I.made ⟨n, t, j, i⟩ late past v y = true) : ∃ τ ∈ (if late then z.2.tags else z.1.tags),
      τ.1 = j ∧ τ.2.1 = up root ⟨if late then t.afterCommit else t, past⟩ ∧ τ.2.2 i = v := by
  obtain ⟨root', e', τ⟩ := (h.logged (.tag ⟨n, t, j, i⟩ late past v) (h.made ▸ (of_decide_eq_true u).2.resolve_left hj) :) hj
  cases e.symm.trans e'; exact τ
theorem Rel.moved (hG : G.Ok) (h : Rel did a recs mem I B z) {x y} (q : Lineage.Quiet x) (d : Does (ora g) x z y z') (w : ¬ isWave x)
    (st : ∀ j S key K, x ≠ .start j (.batch S key K) := by nofun) : Good z' ∧ (∀ τ ∈ z'.2.tags, Signed' did B τ) ∧ leads z'.1 ≤ leads z.1 := by
  obtain ⟨u, -, -, v⟩ := good_step hG x (.inl q) h.good d
  refine ⟨u, fun τ m => (v τ m).elim (h.signed τ) fun v S key K ts msg past e ne => ?_, leads_step hG x h.good d st⟩
  rcases v with v | ⟨_, _, _, _, rfl, -⟩
  exacts [(ne (v ⟨S, key, K, by rw [e]⟩ _ (by rw [e]; rfl))).elim, (w rfl).elim]
theorem does_pure {x : Move G} {y} (h : fixed (ora g) (core x z) = .pure (y, z')) : Does (ora g) x z y z' := by
  unfold Does; rw [h]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem core_after {x : OnlineMove G} {y u} (h : fixed (ora g) (State.answer realHooks x z.2) = .pure (y, u)) :
    fixed (ora g) (core (.online x) z) = .pure (y, z.1, u) := by
  show fixed _ (_ <$> (State.answer realHooks x z.2 >>= _)) = _
  rw [fixed_map, fixed_bind, h, PMF.pure_bind]; exact PMF.pure_map ..
theorem go_sim {u : State G} {e k m : ℕ} {x : Phase G} {x' : OnlineRun G} {p} (he : u.runs[e]? = some x') (seat : x.party = i) (seat' : x'.party = i)
    (task : x.transcript.task = t.afterCommit) (rooted : Rooted x.transcript.past) (dg : x'.transcript = up root x.transcript) (own : x'.own.2 = x.own)
    (head : x'.log.head? = x.log.head?) (wait : x.wait = none) (wait' : x'.wait = none) (kept : x'.result.join = x.result.join)
    (calm : Calm (if k = 0 then 0 else 1) m p) : ∃ y x₁ made u' x₁', lefts g i n (proceed t x p) I = .pure ((y, x₁), { I with made := made ++ I.made }) ∧
      fixed (ora g) (State.settle realHooks e p u) = .pure (y.1, u') ∧ u'.runs = u.runs.set e x₁' ∧ u'.stored = u.stored ∧ u'.attemptsSpent = u.attemptsSpent ∧
      Tagged g n t i true x.transcript.past (up root ⟨t.afterCommit, x.transcript.past⟩) u.tags u'.tags y made ∧
      ∀ no, Phased root i t k ⟨no, x.transcript.past, m, sent y⟩ x₁ x₁' := by
  obtain ⟨kp, w, rp, ek, e'⟩ := settle_eq (ora g) calm.1 he
  have cq := calm.asked (ora g)
  obtain ⟨q, hq⟩ : ∃ q, Hop.eval (ora g) (asked p) = q := ⟨_, rfl⟩
  rw [hq] at ek e' cq
  rw [own] at ek e'
  obtain ⟨tags, made, l, T⟩ := lefts_send (g := g) (n := n) (s := I) (t := t) (late := true) x seat q (up root ⟨t.afterCommit, x.transcript.past⟩) u.tags
  refine ⟨(word x.own q, tags), _, made, ⟨u.runs.set e { next x' x.own q with result := kp }, logged x'.party x'.transcript x.own u.tags q, u.stored, rp, w, u.attemptsSpent⟩,
    { next x' x.own q with result := kp }, (lefts_then _ (lefts_up (still_asked p))).trans (by rw [hq]; exact l), e', rfl, rfl, rfl, ?_, fun no => ?_⟩
  · rw [seat', dg, ← task]; rwa [← task] at T
  cases q with
  | send s κ => exact ⟨seat, seat', task, rfl, rooted, dg, own, rfl, rfl, ek.trans kept, rfl, fun _ u => by cases u; exact ⟨_, _, rfl, cq⟩⟩
  | done b => exact ⟨seat, seat', task, rfl, rooted, dg, own, head, wait'.trans wait.symm, ek, by simp [sent, word, next, wait],
      fun _ u => by cases wait.symm.trans u⟩
  | _ => exact ⟨seat, seat', task, rfl, rooted, dg, own, head, wait'.trans wait.symm, ek.trans kept, by simp [sent, word, next, wait],
      fun _ u => by cases wait.symm.trans u⟩
theorem Party.phase (h : Rel did a recs mem I B z) {b : Book G} (e : B.book i n = some b) (P : Party I B z i n (mem i n) b) {u : State G} {k p x x' ms}
    (rt : B.nonces.lookup (n, b.t) = some root) (at' : u.runs[p.no]? = some x') (ph : Phased root i b.t k p x x')
    (rest : ∀ k' ≠ k, ∀ p' y y', b.phases k' = some p' → (mem i n).phases k' = some y → z.2.runs[p'.no]? = some y' →
      Phased root i b.t k' p' y y' → ∃ y y', ms k' = some y ∧ u.runs[p'.no]? = some y' ∧ Phased root i b.t k' p' y y')
    (none' : ∀ k', (mem i n).phases k' = none → ms k' = none) :
    Party I B (z.1, u) i n { mem i n with phases := update ms k (some x) } { b with phases := update b.phases k (some p) } := by
  obtain ⟨p₁, p₂, p₃, y, y', root', T, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q, old⟩ := P
  cases rt.symm.trans q₂
  refine ⟨p₁, p₂, p₃, y, y', root, T, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q, fun k' => ?_⟩
  by_cases c : k' = k
  · subst c; exact .inr ⟨x, p, x', update_self .., update_self .., at', ph⟩
  simp only [update_of_ne c]
  refine (old k').imp (fun v => ⟨none' _ v.1, v.2⟩) fun ⟨y, p', y', v₁, v₂, v₃, v₄⟩ => ?_
  obtain ⟨w, w', r₁, r₂, r₃⟩ := rest k' c p' y y' v₂ v₁ v₃ v₄
  exact ⟨w, p', w', r₁, v₂, r₂, r₃⟩
theorem later_sim (hG : G.Ok) (h : Rel did a recs mem I B z) {b : Book G} (e : B.book i n = some b) (P : Party I B z i n (mem i n) b)
    {k x p x' r handed tags} (rt : B.nonces.lookup (n, b.t) = some root) (e₂ : b.phases k = some p)
    (e₃ : z.2.runs[p.no]? = some x') (ph : Phased root i b.t k p x x') (q : r.request.1 = []) :
    Sim (lefts g i n (replyAfter b.t (mem i n) k x r handed tags) I) (rights g (if p.waits then do
        let bad ← failing B i n b.t true p.past (if p.took = if k = 0 then 0 else 1 then handed false else r.list) tags
        let (y, made, _) ← play i n b.t (.online (.next p.no r ⟨fun _ => none, handed, bad⟩)) id fun _ _ => (true, r :: p.past)
        pure (y, B.set i n { b with phases := update b.phases k (some ⟨p.no, r :: p.past, p.took + 1, sent y⟩) } made)
      else pure ((.quiet, 0), B)) z) (Now did a recs mem i n) := by
  have hear' := lefts_hear (g := g) (n := n) (s := I) (t := b.t) (late := true) P.1 x r handed tags
  rcases w : x.wait with _ | κ
  · rw [if_neg (by rw [ph.waits, w]; simp), replyAfter, lefts_then _ hear']
    simp only [took, w]; exact sim_idle h
  obtain ⟨m, bd, hd, calm⟩ := ph.flow κ w
  have lt := (List.getElem?_eq_some_iff.1 e₃).1
  have dg : x.transcript = ⟨b.t.afterCommit, x.transcript.past⟩ := by rw [← ph.task]
  rw [if_pos (by rw [ph.waits, w]; rfl), rights_then _ (rights_failing ..), replyAfter, lefts_then _ hear', ← h.made, ph.past,
    show (if p.took = if k = 0 then 0 else 1 then handed false else r.list) = if m.spread then handed false else r.list by
      rw [calm.2.1]; simp only [decide_eq_true_eq]]
  have tk := take_eq (tags := z.2.tags) (apart := fun _ => False) (r := r) (named := fun _ => none) (handed := handed)
    (ok := fun j e => passes g I.made ⟨n, b.t, j, i⟩ true x.transcript.past e (tags j)) w hd ph.wait ph.head (ph.seat'.trans ph.seat.symm)
    fun j hj v u => ⟨id, by rw [ph.dg, dg, ph.seat]; exact h.passing rt hj u⟩
  let y₀ : Phase G := { x with transcript := ⟨x.transcript.task, r :: x.transcript.past⟩, wait := none }
  let y₀' : OnlineRun G := { x' with wait := none, transcript := ⟨x'.transcript.task, r :: x'.transcript.past⟩ }
  have dg' : y₀'.transcript = up root y₀.transcript := by rw [up_cons ph.rooted, ← ph.dg]
  have fin {y x₁ made u' x₁'} (l : lefts g i n ((took x r handed fun j e => passes g I.made ⟨n, b.t, j, i⟩ true x.transcript.past e (tags j)).elim
        (pure ((.quiet, 0), x)) fun y => y.elim (fun y => pure ((y, 0), y₀)) (proceed b.t y₀)) I = .pure ((y, x₁), { I with made := made ++ I.made }))
      (s : (took x r handed fun j e => passes g I.made ⟨n, b.t, j, i⟩ true x.transcript.past e (tags j)).isSome) {bad}
      (m : fixed (ora g) (State.answer realHooks (.next p.no r ⟨fun _ => none, handed, bad⟩) z.2) = .pure (y.1, u'))
      (runs : u'.runs = z.2.runs.set p.no x₁') (rs : u'.stored = z.2.stored) (met : u'.attemptsSpent = z.2.attemptsSpent)
      (T : Tagged g n b.t i true (r :: x.transcript.past) (up root ⟨b.t.afterCommit, r :: x.transcript.past⟩) z.2.tags u'.tags y made)
      (ph' : Phased root i b.t k ⟨p.no, r :: x.transcript.past, p.took + 1, sent y⟩ x₁ x₁') :
      rights g (play i n b.t (.online (.next p.no r ⟨fun _ => none, handed, bad⟩)) id fun _ _ => (true, r :: x.transcript.past)) z =
        .pure ((y, made, countsOf z, countsOf (z.1, u')), z.1, u') ∧
      Now did a recs mem i n { mem i n with phases := update (mem i n).phases k (some x₁) } { I with made := made ++ I.made }
        (B.set i n { b with phases := update b.phases k (some ⟨p.no, r :: x.transcript.past, p.took + 1, sent y⟩) } made) (z.1, u') := by
    have mv := h.moved hG (x := .online (.next ..)) q (does_pure (core_after m)) nofun
    have ne {k' p'} (c : k' ≠ k) (v : b.phases k' = some p') : p.no ≠ p'.no := fun w =>
      c (by have := h.apart _ _ _ _ _ _ _ _ _ _ e e₂ e v w; cases this; rfl)
    refine ⟨rights_play (core_after m) rfl rfl T (by simp only [countsOf]; omega), h.frame mv.1 (met ▸ h.room.2.2) le_rfl le_rfl rfl rs rfl
      (fun _ _ => rfl) (fun e _ v => ?_) (List.Subset.refl _) T.sub (P.phase h e rt (by simp [runs, lt]) ph' (fun k' c p' y y' v₁ v₂ v₃ v₄ =>
        ⟨y, y', v₂, by rw [runs, List.getElem?_set_ne (ne c v₁)]; exact v₃, v₄⟩) fun _ => id) (T.logged (late := true) rt) mv.2.1
      (fun b₀ v => by cases e.symm.trans v; rfl) (fun k' p' v => .inr ?_) fun k₁ p₁ k₂ p₂ v₁ v₂ v₃ => ?_⟩
    · rw [runs, List.getElem?_set_ne (v k _ (update_self ..))]
    · by_cases c : k' = k
      · subst c; cases (update_self ..).symm.trans v; exact ⟨b, p, e, e₂, rfl⟩
      · exact ⟨b, p', e, (update_of_ne c ..).symm.trans v, rfl⟩
    · by_cases c : k₁ = k
      · subst c; cases (update_self ..).symm.trans v₁; exact (lt.not_ge v₃).elim
      · exact ((h.lt e ((update_of_ne c ..).symm.trans v₁)).not_ge v₃).elim
  rcases took_cases w hd r handed (fun j e => passes g I.made ⟨n, b.t, j, i⟩ true x.transcript.past e (tags j)) with ⟨y, e₄, ns⟩ | e₄
  · obtain ⟨u, v⟩ := fin (y := (y, 0)) (x₁ := y₀) (made := []) (u' := { z.2 with runs := z.2.runs.set p.no y₀' }) (x₁' := y₀')
      (by rw [e₄]; rfl) (by rw [e₄]; rfl)
      (bad := univ.filter fun j => passes g I.made ⟨n, b.t, j, i⟩ true x.transcript.past ((if m.spread then handed false else r.list) j) (tags j) = false)
      (by simp only [State.answer, e₃, tk, e₄]; rfl) rfl rfl rfl (.inl ⟨rfl, rfl, rfl⟩)
      ⟨ph.seat, ph.seat', ph.task, rfl, ph.rooted.cons, dg', ph.own, ph.head, rfl, ph.kept, ns, nofun⟩
    rw [e₄]; exact sim_pure rfl (rights_then _ u) v
  obtain ⟨y, x₁, made, u', x₁', l, m', runs, rs, met, T, ph'⟩ := go_sim (g := g) (n := n) (I := I) (t := b.t) (root := root) (k := k)
    (u := { z.2 with runs := z.2.runs.set p.no y₀' }) (e := p.no) (x := y₀) (x' := y₀') (by simp [lt]) ph.seat ph.seat' ph.task ph.rooted.cons
    dg' ph.own ph.head rfl rfl ph.kept ⟨calm.1 r _, calm.2.2 r _⟩
  obtain ⟨u, v⟩ := fin (by rw [e₄]; exact l) (by rw [e₄]; rfl)
      (bad := univ.filter fun j => passes g I.made ⟨n, b.t, j, i⟩ true x.transcript.past ((if m.spread then handed false else r.list) j) (tags j) = false)
      (by simp only [State.answer, e₃, tk, e₄]; exact m')
    (runs.trans (List.set_set ..)) rs met T (ph' _)
  rw [e₄]; exact sim_pure (lefts_then _ l) (rights_then _ u) v
theorem sign_sim (hG : G.Ok) (h : Rel did (a + 1) recs mem I B z) {b : Book G} (e : B.book i n = some b) (P : Party I B z i n (mem i n) b)
    {k x p x' S key K} {r : Request (types G V)} {ts} (rt : B.nonces.lookup (n, b.t) = some root) (e₁ : (mem i n).phases 0 = some x) (e₂ : b.phases 0 = some p)
    (e₃ : z.2.runs[p.no]? = some x') (ph : Phased root i b.t 0 p x x') (ht : b.t.afterCommit = .batch S key K) (aux : r.aux = .attempts ts)
    (both : (mem i n).phases (k + 1) = none ↔ b.phases (k + 1) = none) (up' : ∀ j r, did j r → did' j r) (now : did' i r) :
    Sim (lefts g i n (sign b.t D.level i (mine recs i) (mem i n) (k + 1) x r ts) I) (rights g (
      if b.phases (k + 1) = none ∧ r.share = holding G V D.level (B.kept.map (·.2)) key ∧ r.signers = S ∧ ts.length ≤ 32 then do
        let past := { request := (ts, r.msg) } :: p.past
        let (y, made, c, c') ← play i n b.t (.online (.sign p.no ts r.msg)) id fun _ _ => (true, past)
        pure (y, if c.phases < c'.phases then
          B.set i n { b with phases := update b.phases (k + 1) (some ⟨c.phases, past, 0, sent y⟩) } made else B)
      else pure ((.quiet, 0), B)) z) (Now did' a recs mem i n) := by
  have h' := h.mono up' (Nat.le_succ a)
  have xt : x.transcript.task = .batch S key K := ph.task.trans ht
  have pub : (mine recs i).map (·.2.1) = B.kept.map (·.2) := by
    rw [h.kept, mine, List.map_map, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
  have lt := (List.getElem?_eq_some_iff.1 e₃).1
  split_ifs with u
  swap
  · have : sign b.t D.level i (mine recs i) (mem i n) (k + 1) x r ts = idle (mem i n) := by
      unfold sign; split
      · rename_i v _; cases xt.symm.trans v
        exact if_neg fun w => u ⟨both.1 w.1, pub ▸ w.2.1, w.2.2.1, w.2.2.2.2.1⟩
      · rfl
    rw [this]; exact sim_idle h'
  have refused (v : State.answer realHooks (.sign p.no ts r.msg) z.2 = pure (.quiet, z.2)) (l : sign b.t D.level i (mine recs i) (mem i n) (k + 1) x r ts = idle (mem i n)) {f}
      (hf : f ((.quiet, 0), [], countsOf z, countsOf z) = pure ((.quiet, 0), B)) :
      Sim (lefts g i n (sign b.t D.level i (mine recs i) (mem i n) (k + 1) x r ts) I) (rights g (play i n b.t (.online (.sign p.no ts r.msg)) id
        (fun _ _ => (true, { request := (ts, r.msg) } :: p.past)) >>= f) z) (Now did' a recs mem i n) := by
    rw [l, rights_then _ (rights_play (y := (.quiet, 0)) (made := []) (d := x.transcript) (old := []) (new := []) (core_after (by rw [v]; rfl))
      rfl rfl (.inl ⟨rfl, rfl, rfl⟩) rfl), hf]
    exact sim_idle h'
  have kept := ph.kept
  rcases hk : x'.result with _ | _ | pool
  iterate 2
    refine refused (by simp only [State.answer, e₃, hk]) ?_ (by simp)
    rw [hk] at kept; unfold sign; split
    · rename_i v; rw [v] at kept; cases kept
    · rfl
  have xk : x.result = some (some pool) := by
    rw [hk] at kept; rcases v : x.result with _ | _ | _ <;> rw [v] at kept <;> cases kept; rfl
  by_cases w : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none
  swap
  · refine refused (by simp only [State.answer, e₃, hk]; exact if_neg fun v => w ⟨v.1, v.2.1, v.2.2.1⟩) ?_ (by simp)
    simp only [sign, xt, xk]; exact if_neg fun v => w ⟨v.2.2.2.1, v.2.2.2.2.2⟩
  let left : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
  let met := z.2.attemptsSpent + if x'.transcript.task.IsLeader x'.party then ts.length else 0
  have hm : met + 32 * a ≤ G.maxAttempts := by have := h.room.2.2; have := u.2.2.2; simp only [met]; split_ifs <;> omega
  let y₀ : Phase G := ⟨i, ⟨x.transcript.task, { request := (ts, r.msg) } :: x.transcript.past⟩, x.own, [], none, none⟩
  let y₀' : OnlineRun G := ⟨x'.party, ⟨x'.transcript.task, { request := (ts, r.msg) } :: x'.transcript.past⟩, x'.own, [], none, none⟩
  let l₀ := z.2.runs.set p.no { x' with result := some (some left) }
  have len : l₀.length = z.2.runs.length := List.length_set
  obtain ⟨y, x₁, made, u', x₁', l, m', runs, rs, mt, T, ph'⟩ := go_sim (g := g) (n := n) (I := I) (t := b.t) (root := root) (k := k + 1)
    (u := { z.2 with attemptsSpent := met, runs := l₀ ++ [y₀'] }) (e := z.2.runs.length) (x := y₀) (x' := y₀') (by rw [← len]; simp) rfl ph.seat' ph.task
    ph.rooted.cons (by rw [up_cons ph.rooted, ← ph.dg]) ph.own rfl rfl rfl rfl (calm_signing (t := x.transcript.task) (i := i) pool ts r.msg)
  have m : fixed (ora g) (State.answer realHooks (.sign p.no ts r.msg) z.2) = .pure (y.1, u') := by
    simp only [State.answer, e₃, hk]
    rw [if_pos ⟨w.1, w.2.1, w.2.2, le_trans (Nat.le_add_right ..) hm⟩, ← m', show x.transcript.task = x'.transcript.task by rw [ph.dg]; rfl, ← ph.seat']
  have runs' : u'.runs = l₀ ++ [x₁'] := by rw [runs, ← len]; simp
  obtain ⟨gd, -, -, tg⟩ := good_step hG (.online (.sign ..)) (.inl trivial) h.good (does_pure (core_after m))
  have ne {k' p'} (c : k' ≠ 0) (v : b.phases k' = some p') : p.no ≠ p'.no := fun w =>
    c (by have := h.apart _ _ _ _ _ _ _ _ _ _ e e₂ e v w; cases this; rfl)
  refine sim_pure (y := y) (m := { mem i n with phases := update (update (mem i n).phases 0 (some { x with result := some (some left) })) (k + 1) (some x₁) })
    ?_ ((rights_then _ (rights_play (core_after m) rfl (by rw [ph.past]) T (by simp only [countsOf]; omega))).trans (by
      dsimp only; rw [if_pos (by simp [countsOf, runs', len]), ph.past]; rfl)) (h'.frame gd (mt ▸ hm) le_rfl le_rfl rfl rs rfl (fun _ _ => rfl) (fun e lt' v => ?_)
      (List.Subset.refl _) T.sub (P.phase h' e (p := ⟨z.2.runs.length, y₀.transcript.past, 0, sent y⟩) rt (by rw [runs', ← len]; simp) (ph' _) (fun k' c p' y y' v₁ v₂ v₃ v₄ => ?_)
        fun k' v => ?_) (T.logged (late := true) rt) (fun τ mτ => ?_) (fun b₀ v => by cases e.symm.trans v; rfl) (fun k' p' v => ?_)
      fun k₁ p₁ k₂ p₂ v₁ v₂ v₃ v₄ => ?_)
  · simp only [sign, xt, xk]
    rw [if_pos ⟨both.2 u.1, pub ▸ u.2.1, u.2.2.1, w.1, u.2.2.2, w.2⟩, ← xt]; exact lefts_then _ l
  · rw [runs', List.getElem?_append_left (len ▸ lt'), List.getElem?_set_ne (v 0 p (by simpa using e₂))]
  · rw [runs', List.getElem?_append_left (len ▸ (List.getElem?_eq_some_iff.1 v₃).1)]
    by_cases c₀ : k' = 0
    · subst c₀; cases e₂.symm.trans v₁; cases e₁.symm.trans v₂
      exact ⟨_, { x' with result := some (some left) }, update_self .., by simp [l₀, lt], { ph with kept := rfl }⟩
    · exact ⟨y, y', (update_of_ne c₀ ..).trans v₂, (List.getElem?_set_ne (ne c₀ v₁)).trans v₃, v₄⟩
  · rw [update_of_ne fun c => by subst c; cases e₁.symm.trans v]; exact v
  · refine (tg τ mτ).elim (h'.signed τ) fun v S' key' K' ts' msg past e' ne' => ?_
    rcases v with v | ⟨_, _, _, d, v₁, v₂, v₃⟩
    · exact (ne' (v ⟨S', key', K', by rw [e']⟩ _ (by rw [e']; rfl))).elim
    cases v₁
    simp only [Approvals.late, List.getElem?_map, e₃, Option.map_some, Option.some.injEq, Prod.mk.injEq] at v₂
    rw [v₃, ← v₂.2, show x'.transcript.task = .batch S key K by rw [ph.dg]; exact xt] at e'
    cases e'
    obtain ⟨-, -, ⟨S₀, key₀, K₀, bt, mk⟩, -⟩ := P
    obtain ⟨_, _, bt'⟩ := Core.after_batch ht
    cases bt.symm.trans bt'
    rw [← v₂.1, ph.seat', ← u.2.1, ← u.2.2.1, ← aux]; exact ⟨mk, now⟩
  · by_cases c : k' = k + 1
    · subst c; cases (update_self ..).symm.trans v; exact .inl le_rfl
    · exact .inr ⟨b, p', e, (update_of_ne c ..).symm.trans v, rfl⟩
  · have at' {k' p' q} (v : update b.phases (k + 1) q k' = some p') (w : z.2.runs.length ≤ p'.no) : k' = k + 1 :=
      by_contra fun c => (h.lt e ((update_of_ne c ..).symm.trans v)).not_ge w
    rw [at' v₁ v₃, at' v₂ (v₄ ▸ v₃)]
end MoulinMajority.Sessions
