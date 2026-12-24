import OneRound.TicketsProofInv

/-! The game of the two-round protocol is the bookkeeping game with the values that its oracle prescribes. -/

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

namespace OneRound.Tickets

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server W V Key : Type} [Fintype Server]
  [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

local notation "𝒢" => game B F M C word typed
local notation "Book'" => Book X Server W V Key C I T L

section
variable (Q : Oracle (Value Y Server W V Key T L))
def q₁ (p : Salted Server W V T L) : V := Q (.h₁ p)
def q₂ (p : V × W) : V × V := Q (.h₂ p)
def qf (σ : Server → Key) (k : Server) (x : Input Server V T L) : V := Q (.prf k (σ k) x)
@[simp] theorem run_h₁ (p) : (h₁ p).run Q = q₁ Q p := rfl
@[simp] theorem run_h₂ (p) : (h₂ p).run Q = q₂ Q p := rfl
theorem run_prf (σ : Server → Key) (k x) : (prf k (σ k) x).run Q = qf Q σ k x := rfl
end

variable (tab : Server → Input Server V T L → V)

/-- The prescribed salt. -/
noncomputable def salt (z : Ticket Server T L) (k : Server) : Option V :=
  if k ∈ z.1.1 then some (tab k (.inl z)) else none

variable (M) in
/-- The salt that a client holds. -/
noncomputable def held (a : Met Server V T L) (k : Server) : Option V :=
  if k ∈ M then a.2 k else (a.2 k).map fun _ => tab k (.inl a.1)

variable (M) in
noncomputable def realVals (Q : Oracle (Value Y Server W V Key T L)) (pw : W) (ty : I → W) (s : V) (hide : V → V) :
    Vals Y Server W V Key I T L :=
  let c (z : Ticket Server T L) : V := s + ∑ k ∈ z.1.1, tab k (.inr (z, q₁ Q (z, salt tab z, pw)))
  { ask := Q, tab, c
    C := (q₂ Q (s, pw)).1
    digest a m := q₁ Q (a.1, held M tab a, ty m)
    accept a m d sum :=
      let y := q₂ Q (c a.1 - (∑ k ∈ a.1.1.1 \ M, tab k (.inr (a.1, d)) + sum), ty m)
      if y.1 = (q₂ Q (s, pw)).1 then some (hide y.2) else none }

variable (M) in
noncomputable def fillPart (S : Sets Server T) (k : Server) (p : Part V L) : Part V L :=
  if k ∈ M then p else { p with u := tab k (.inl (S, p.j)) }

variable (M) in
noncomputable def fillRep (k : Server) : Option (Req Server V T L) → Rep V L → Rep V L
  | some (.salt S _), .inl p => .inl (fillPart M tab S k p)
  | some (.digest z d), .inr r => .inr (if k ∈ M then r else tab k (.inr (z, d)))
  | _, r => r

variable (v : Vals Y Server W V Key I T L) (ty : I → W)

variable (M) in
noncomputable def fillClient : BClient Server V I T L → Client Server W V T L
  | .fresh S => .fresh S
  | .opened S => .opened S
  | .again S j first => .again S j fun k => (first k).map (fillPart M v.tab S k)
  | .asked a tried m _ => .asked ⟨a.1, held M v.tab a, v.c a.1, v.C, tried.map ty⟩ (ty m)
  | .failed a tried => .failed ⟨a.1, held M v.tab a, v.c a.1, v.C, tried.map ty⟩
  | .done _ => .done

noncomputable def fill (b : Book') (wrong : Prop) : (𝒢).Run :=
  ⟨b.state, b.session, fun c => (b.client c).map (fillClient M v ty), b.sent,
    fun c k => (b.inbox c k).map (Option.map (fillRep M v.tab k (b.sent c k))), b.asked, b.requests, b.tests, wrong⟩

variable {tab v ty}

@[simp] theorem fillPart_j (S k) (p : Part V L) : (fillPart M tab S k p).j = p.j := by unfold fillPart; split_ifs <;> rfl
@[simp] theorem fillPart_c (S k) (p : Part V L) : (fillPart M tab S k p).c = p.c := by unfold fillPart; split_ifs <;> rfl
@[simp] theorem fillPart_C (S k) (p : Part V L) : (fillPart M tab S k p).C = p.C := by unfold fillPart; split_ifs <;> rfl
@[simp] theorem fillPart_earlier (S k) (p : Part V L) : (fillPart M tab S k p).earlier = p.earlier := by
  unfold fillPart; split_ifs <;> rfl

theorem fillRep_corrupt {k} (hk : k ∈ M) (sent) (r : Rep V L) : fillRep M tab k sent r = r := by
  unfold fillRep; split <;> simp [fillPart, hk]

theorem pick_fill (S) (parts : Server → Option (Part V L)) :
    pick (fun k => (parts k).map (fillPart M tab S k)) = pick parts := by
  simp only [pick, Option.map_eq_some_iff, exists_exists_and_eq_and, fillPart_j, fillPart_earlier]

section
variable {Q : Oracle (Value Y Server W V Key T L)} {pw : W} {s : V} {hide : V → V}

local notation "v₀" => realVals M tab Q pw ty s hide

/-- A step of a client agrees with a step of the bookkeeping. -/
def Matches (r' : Step Server W V T L) (r : BStep Server V I T L) : Prop :=
  r'.1 = fillClient M v₀ ty r.1 ∧ r'.2.1 = r.2.1 ∧ r'.2.2.map (Option.map hide) = r.2.2

theorem digest_fill (inj : Function.Injective ty) (a tried m) :
    Matches (M := M) (tab := tab) (ty := ty) (Q := Q) (pw := pw) (s := s) (hide := hide)
      ((digest ⟨a.1, held M tab a, (v₀).c a.1, (v₀).C, tried.map ty⟩ (ty m)).run Q) (bdigest v₀ a tried m) := by
  simp only [digest, bdigest, List.mem_map_of_injective inj]
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem agree_fill (hM : #M < T) (inj : Function.Injective ty) {ses} {c : C} {S parts} (m)
    (fine : ∀ k ∉ M, ∀ p, parts k = some p → Fine v₀ ses c k S p) :
    Matches (M := M) (tab := tab) (ty := ty) (Q := Q) (pw := pw) (s := s) (hide := hide)
      ((agree S (fun k => (parts k).map (fillPart M tab S k)) (ty m)).run Q) (bagree v₀ S parts m) := by
  simp only [agree, bagree, chosen, Option.map_eq_some_iff, exists_exists_and_eq_and, fillPart_j, fillPart_c, fillPart_C]
  split_ifs with h
  · have spec := h.choose_spec
    generalize h.choose = t at spec
    obtain ⟨k, hk, hkM⟩ := exists_mem_notMem_of_card_lt_card (s := M) (t := S.1) (by rwa [S.2])
    obtain ⟨p, hp, rfl⟩ := spec k hk
    obtain ⟨-, hc, hC⟩ := fine k hkM p hp
    convert digest_fill (M := M) (tab := tab) (Q := Q) (pw := pw) (s := s) (hide := hide) inj
      ((S, p.j), fun k => if k ∈ S.1 then (parts k).map (·.u) else none) [] m using 4
    · funext i
      by_cases hi : i ∈ S.1
      · obtain ⟨q, hq, e⟩ := spec i hi
        have : q.j = p.j := congrArg Prod.fst e
        by_cases hiM : i ∈ M <;> simp [held, hi, hq, fillPart, hiM, this]
      · simp [held, hi]
    · rfl
  · exact ⟨rfl, rfl, rfl⟩

theorem parts_fill {b : Book'} {c S} (hs : ∀ k req, b.sent c k = some req → ∃ j, req = .salt S j) (k) :
    ((b.replies c k).map (fillRep M tab k (b.sent c k))).bind Sum.getLeft? =
      ((b.replies c k).bind Sum.getLeft?).map (fillPart M tab S k) := by
  cases hk : b.sent c k with
  | none => simp [Book.replies, hk]
  | some req =>
    obtain ⟨j, rfl⟩ := hs k req hk
    rcases b.replies c k with _ | p | r <;> simp [fillRep]

theorem next_fill (hM : #M < T) (inj : Function.Injective ty) {b : Book'} (h : Inv M v₀ b) {c now}
    (hc : b.client c = some now) (m) :
    Matches (M := M) (tab := tab) (ty := ty) (Q := Q) (pw := pw) (s := s) (hide := hide)
      ((next (fillClient M v₀ ty now) (ty m) fun k => (b.replies c k).map (fillRep M tab k (b.sent c k))).run Q)
      (bnext M v₀ now m (b.replies c)) := by
  have fits := h.fits c now hc
  cases now with
  | fresh S => exact ⟨rfl, rfl, rfl⟩
  | opened S =>
    simp only [next, bnext, fillClient, parts_fill fits, Option.map_eq_none_iff, Option.map_map, Function.comp_def,
      fillPart_j, pick_fill]
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · exact agree_fill hM inj m (h.parts fits)
    · generalize pick (fun k => (b.replies c k).bind Sum.getLeft?) = o
      cases o <;> exact ⟨rfl, rfl, rfl⟩
  | again S j first =>
    simp only [next, bnext, fillClient, parts_fill fits.1, Option.map_map, Function.comp_def, fillPart_j]
    have fine : ∀ k ∉ M, ∀ p, (if (first k).map (·.j) = some j then first k else (b.replies c k).bind Sum.getLeft?) = some p →
        Fine v₀ b.session c k S p := fun k hk p hp => by
      split_ifs at hp
      exacts [fits.2 k hk p hp, h.parts fits.1 k hk p hp]
    have := agree_fill hM inj m fine
    convert this using 4
    split_ifs <;> rfl
  | asked a tried m' d =>
    have answers (k) (hk : k ∈ a.1.1.1) : ((b.replies c k).map (fillRep M tab k (b.sent c k))).bind Sum.getRight? =
        ((b.replies c k).bind Sum.getRight?).map fun r => if k ∈ M then r else tab k (.inr (a.1, d)) := by
      rw [fits.1 k, ite_eq_left hk]
      rcases b.replies c k with _ | p | r <;> simp [fillRep]
    have refused : (∃ k ∈ a.1.1.1, ((b.replies c k).map (fillRep M tab k (b.sent c k))).bind Sum.getRight? = none) ↔
        ∃ k ∈ a.1.1.1, (b.replies c k).bind Sum.getRight? = none :=
      exists_congr fun k => and_congr_right fun hk => by simp [answers k hk]
    simp only [next, bnext, fillClient, refused]
    split_ifs with hr
    · exact ⟨rfl, rfl, rfl⟩
    have sum : ∑ k ∈ a.1.1.1, (((b.replies c k).map (fillRep M tab k (b.sent c k))).bind Sum.getRight?).getD 0 =
        ∑ k ∈ a.1.1.1 \ M, tab k (.inr (a.1, d)) + corrupt M a.1.1 (b.replies c) := by
      rw [← sum_inter_add_sum_sdiff a.1.1.1 M, add_comm, corrupt]
      congr 1 <;> refine sum_congr rfl fun k hk => ?_
      · obtain ⟨hk, hkM⟩ := mem_sdiff.1 hk
        obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 fun e => hr ⟨k, hk, e⟩
        simp [answers k hk, e, hkM]
      · obtain ⟨hk, hkM⟩ := mem_inter.1 hk
        simp [answers k hk, hkM]
    by_cases hy : (q₂ Q ((v₀).c a.1 - (∑ k ∈ a.1.1.1 \ M, tab k (.inr (a.1, d)) + corrupt M a.1.1 (b.replies c)),
        ty m')).1 = (q₂ Q (s, pw)).1 <;>
      simp only [realVals] at hy <;> simp [sum, hy, Matches, fillClient, realVals]
  | failed a tried => exact digest_fill inj a tried m
  | done a => exact ⟨rfl, rfl, rfl⟩

end

theorem fill_keep (b : Book') (w c k rep) : fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v ty (b.keep c k rep) w =
    (fill v ty b w).keep c k (rep.map (fillRep M v.tab k (b.sent c k))) := by
  simp only [fill, Book.keep, Scheme.Game.Run.keep, Scheme.Game.Run.mk.injEq, true_and, and_true]
  funext c' k'
  by_cases hc : c' = c
  · subst hc; by_cases hk : k' = k
    · subst hk; simp
    · simp [hk]
  · simp [hc]

theorem fill_reply {k} (hk : k ∉ M) (state held req) (C c) :
    ((act B k state held req).reply 0 C c).map (fillRep M tab k (some req)) = (act B k state held req).reply (tab k) C c := by
  cases ha : act B k state held req with
  | refuse => rfl
  | salt z e => obtain ⟨⟨j, rfl⟩, -⟩ := act_salt ha; simp [Act.reply, fillRep, fillPart, hk]
  | answer z d => obtain rfl := (act_answer.1 ha).1; simp [Act.reply, fillRep, hk]

variable {Q : Oracle (Value Y Server W V Key T L)} {pw : D} {s : V} {σ : Server → Key} {hide : V → V}

local notation "v₁" => realVals M (qf Q σ) Q (word pw) (fun m => typed m pw) s hide

/-- The values that the set-up gives to `k`. -/
noncomputable def stored (v : Vals Y Server W V Key I T L) (σ : Server → Key) (k : Server) : Stored Server V Key T L :=
  ⟨σ k, v.C, fun z => if k ∈ z.1.1 then some (v.c z) else none⟩

theorem run_setup : (setup (word pw) (s, σ)).run Q = ((q₂ Q (s, word pw)).2, stored v₁ σ) := by
  simp only [setup, Alg.run_bind', run_h₂, run_h₁, run_prf, Alg.run_each, Alg.run_pure, Alg.run_ite, Alg.run_map,
    realVals, sum_ite_mem, univ_inter]
  rfl

theorem step_fill (hM : #M < T) (inj : Function.Injective fun m => typed m pw) {b : Book'} (h : Inv M v₁ b) (w key)
    (x : (𝒢).Move) :
    ∃ w', (Scheme.Game.Parties.step (G := 𝒢) ⟨Alg.query, fun k _ => serve B k (stored v₁ σ k),
        fun _ m now => next now (typed m pw), key, hide⟩ (fill v₁ (fun m => typed m pw) b w) x).run Q =
      ((b.step v₁ x).1, fill v₁ (fun m => typed m pw) (b.step v₁ x).2 w') := by
  cases x with
  | query x _ => exact ⟨w, rfl⟩
  | request k n req =>
    refine ⟨w, ?_⟩
    simp only [Scheme.Game.Parties.step, Book.step]
    split_ifs
    · rfl
    · simp only [Scheme.Game.Parties.handle, Alg.run_bind', stored, run_serve, Alg.run_pure]
      rfl
  | start c S =>
    refine ⟨w, ?_⟩
    simp only [Scheme.Game.Parties.step, Book.step, Alg.run_pure, fill, Option.map_eq_none_iff]
    split_ifs
    · simp only [Prod.mk.injEq, Scheme.Game.Run.mk.injEq, true_and, and_true]
      funext c'
      by_cases e : c' = c <;> simp [e, fillClient]
    · rfl
  | deliver c k =>
    refine ⟨w, ?_⟩
    simp only [Scheme.Game.Parties.step, Book.step]
    have sent : (fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v₁ (fun m => typed m pw) b w).sent c k = b.sent c k := rfl
    rw [sent]
    cases hs : b.sent c k with
    | none => rfl
    | some req =>
      have inbox : (fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v₁ (fun m => typed m pw) b w).inbox c k ≠ none ↔
        b.inbox c k ≠ none := by simp [fill]
      simp only [inbox]
      split_ifs with hk
      · rfl
      · have sent' : ∀ a, (b.apply k (.inr c) a).sent c k = some req := fun _ => hs
        simp only [Scheme.Game.Parties.handle, Alg.run_bind', stored, run_serve, Alg.run_pure, fill_keep, sent', Book.act,
          fill_reply (not_or.1 hk).1]
        refine Prod.ext ?_ rfl
        change Option.isSome (Act.reply _ _ _ (act B k (b.state k) (b.session k (.inr c)) req)) = _
        cases act B k (b.state k) (b.session k (.inr c)) req <;> rfl
  | reply c k rep =>
    refine ⟨w, ?_⟩
    have inbox : (fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v₁ (fun m => typed m pw) b w).inbox c k = none ↔
      b.inbox c k = none := by simp [fill]
    simp only [Scheme.Game.Parties.step, Book.step, Alg.run_pure, inbox]
    split_ifs with hk
    · simp [fill_keep, fillRep_corrupt hk.1]
    · rfl
  | refuse c k => exact ⟨w, by simp [Scheme.Game.Parties.step, Book.step, fill_keep]⟩
  | advance c m =>
    simp only [Scheme.Game.Parties.step, Book.step]
    have client : (fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v₁ (fun m => typed m pw) b w).client c =
      (b.client c).map (fillClient M v₁ fun m => typed m pw) := rfl
    rw [client]
    cases hc : b.client c with
    | none => exact ⟨w, rfl⟩
    | some now =>
      have waits : (∃ k, (fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v₁ (fun m => typed m pw) b w).sent c k ≠ none ∧
          (fill (B := B) (F := F) (M := M) (word := word) (typed := typed) v₁ (fun m => typed m pw) b w).inbox c k = none) ↔
          b.Waits c := by simp [fill, Book.Waits]
      simp only [Option.map_some, waits]
      by_cases hw : b.Waits c
      · exact ⟨w, by simp only [ite_eq_left hw]; rfl⟩
      simp only [ite_eq_right hw]
      obtain ⟨e₁, e₂, e₃⟩ := next_fill hM inj h hc m
      have replies (k) [Decidable (b.sent c k = none)] : (if b.sent c k = none then none else
          ((b.inbox c k).map (Option.map (fillRep M (v₁).tab k (b.sent c k)))).join) =
          (b.replies c k).map (fillRep M (qf Q σ) k (b.sent c k)) := by
        unfold Book.replies
        split_ifs
        · rfl
        · rcases b.inbox c k with _ | _ | _ <;> rfl
      have test : ((∃ k req, b.sent c k = some req ∧ req.Last) ∧ ∀ k, b.sent c k ≠ none →
          (b.inbox c k).map (Option.map (fillRep M (v₁).tab k (b.sent c k))) ≠ some none) ↔ b.Test c := by
        refine and_congr (exists_congr fun k => ⟨?_, ?_⟩) (forall₂_congr fun k _ => ?_)
        · rintro ⟨_ | ⟨z, d⟩, hs, last⟩
          exacts [last.elim, ⟨z, d, hs⟩]
        · rintro ⟨z, d, hs⟩
          exact ⟨_, hs, trivial⟩
        · rcases b.inbox c k with _ | _ | _ <;> simp
      simp only [Alg.run_bind', Alg.run_pure, fill, Book.moved]
      generalize hr : Alg.run Q (next _ _ _) = r
      have hr' : (next (fillClient M v₁ (fun m => typed m pw) now) (typed m pw) fun k =>
          (b.replies c k).map (fillRep M (qf Q σ) k (b.sent c k))).run Q = r := by
        rw [← hr]
        congr
        funext k
        exact (replies k).symm
      rw [hr'] at e₁ e₂ e₃
      simp only [e₁, e₂, e₃]
      refine ⟨w ∨ ∃ k, r.2.2 = some (some k) ∧ k ≠ key, Prod.ext rfl ?_⟩
      simp only [Scheme.Game.Run.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_, @if_congr _ _ _ (_) (_) _ _ _ _ test rfl rfl⟩
      · funext c'
        by_cases e : c' = c <;> simp [e]
      · funext c' k
        by_cases e : c' = c <;> simp [e]

/-- The run of the bookkeeping game. -/
noncomputable def book (A : (𝒢).Adversary) (qS qH qU : ℕ) (v : Vals Y Server W V Key I T L) (σ : Server → Key) (key : V) :
    Bool × Book' :=
  (A key fun k => stored v σ k).drive (fun b x => Book.step v b x) (Book.Within qS qH qU) .init

theorem play_eq (hM : #M < T) (inj : Function.Injective fun m => typed m pw) (A : (𝒢).Adversary) (qS qH qU real random coins) :
    ((Scheme.Game.play A (·.Within qS qH qU) real (pw, random, (s, σ), coins)).run Q).1 =
      (book A qS qH qU (realVals M (qf Q σ) Q (word pw) (fun m => typed m pw) s fun k => if real then k else random) σ
        (if real then (q₂ Q (s, word pw)).2 else random)).1 := by
  simp only [Scheme.Game.play, Alg.run_bind', Alg.run_play, book,
    run_setup (M := M) (typed := typed) (hide := fun k => if real then k else random)]
  refine Alg.drive_sim (R := fun b r =>
    let v := realVals M (qf Q σ) Q (word pw) (fun m => typed m pw) s fun k => if real then k else random
    Inv M v b ∧ ∃ w, r = fill v (fun m => typed m pw) b w) ?_ _ _ _ ⟨Inv.init _, False, rfl⟩
  rintro b _ x ⟨h, w, rfl⟩
  obtain ⟨w', e⟩ := step_fill hM inj h w (q₂ Q (s, word pw)).2 x
  rw [e]
  exact ⟨rfl, Iff.rfl, h.step x, w', rfl⟩

end OneRound.Tickets
