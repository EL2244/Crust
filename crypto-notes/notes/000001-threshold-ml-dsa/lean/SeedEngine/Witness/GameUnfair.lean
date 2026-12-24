import SeedEngine.Witness.GameNoRow
/-! # Control in the game: coins that are not uniform

The program of `Witness.GameNoRow` draws a residue and keeps its square. Here it reads the coin zero from each answer of the hash, and it
meets all rules but `Program.Fair`. Each weight is zero, so the coordinator adds 1 to the reply and two honest holders pass with
points of the square plus 1. In each use of the functionality their points give the square. -/
noncomputable section
namespace SeedEngine.Witness

/-- The program with the tuples of the hash as its coins and expansions. -/
@[reducible] def tupled {G : Setting} (P : G.Program) : G.Program :=
  { P with coins := fun _ => Prod.fst, expand := fun _ => Prod.fst }

/-- **This drops one rule only.** A program meets all rules exactly if it is fair and meets them once it takes the tuples. -/
theorem good_iff {G : Setting} [G.Chosen] {P : G.Program} {M : G.Matching} {X : G.Profile} :
    P.Good M X ↔ P.Fair ∧ (tupled P).Good M X := by
  have run (h x named r) : (tupled P).run h x named r = P.run h x named r := by
    induction r with
    | zero => rfl
    | succ r ih => funext p; simp only [Setting.Program.run, ih]; rfl
  refine ⟨fun h => ⟨h.shape.fair, { h with
    shape := { h.shape with fair := Setting.Program.fair_first rfl rfl }, cancels := fun a b x named r => ?_ }⟩,
    fun ⟨f, h⟩ => { h with shape := { h.shape with fair := f }, cancels := fun a b x named r => ?_ }⟩
  · rw [run, run]
    exact h.cancels a b x named r
  · rw [← run, ← run]
    exact h.cancels a b x named r

open Setting Common Finset in
/-- The claim `Realizes` with no rule on how programs read coins: each program meets the rules once it takes the tuples. -/
def RealizesUnfair : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → (tupled y.prog).Good (M y.prog) X ∧ #y.fields ≤ X.width) → 2 ≤ X.width → X.used.Nonempty →
  X.rowed ⊆ X.used → ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((real X).law A) ((ideal X M).law A) ≤ bound X N k link

namespace NoRow.Unfair
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- The program that reads the coin zero. -/
@[reducible] def flat : D.Program := { square with coins := fun _ _ => 0 }

/-- The profile of this program. -/
@[reducible] def Y : D.Profile := { X with parse := fun x => some ⟨flat, x.salt, fun _ _ => x.source⟩ }

theorem good : (tupled flat).Good (matching flat) Y := { NoRow.good with shape := { NoRow.shape with } }

theorem output_eq (h : D.Hand) (x named r b) : flat.wire (given b) none h (flat.run h x named (r + 1)) =
    if b then drawn h.t else drawn h.t * drawn h.t := by
  have same : ∀ r, flat.run h x named r = square.run h x named r := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => funext p; simp only [Program.run, ih]; rfl
  rw [same]
  exact NoRow.output_eq h x named r b

/-! ## The engine -/

theorem last_eq : flat.last = 1 := by simp [Program.last, Program.closing, Program.span, Program.height]

theorem blinded_zero (o W v b) (hv : (Seen.step v 1).coins = 0) : flat.blinded (.odd ()) o W v b = 0 := by
  have row : ∀ l, flat.omega (.odd ()) v l = 0 := fun l => by
    rw [Program.omega, show (Seen.step v flat.depth).coins = 0 from hv]
    simp
  have : ∀ i s, flat.tested (.odd ()) o W v i s = 0 := fun i s => by
    rcases i with _ | i
    · exact if_neg not_linked
    · rw [Program.tested, if_neg (by simp [Program.Folds])]
      split_ifs
      · rw [List.sum_eq_zero, show (flat.batch (.odd ()) o W v).Z s = 0 from neg_eq_zero.2 (List.sum_eq_zero ?_), sub_zero]
        · intro x hx
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          simp [row]
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          obtain ⟨l, -, ha⟩ := List.mem_flatMap.1 ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          simp [row]
      · rfl
  simp [Program.blinded, this]

/-- A run with the salts `ν`, after Join. -/
def run (ν : Fin 4 → Dg) (v : D.View) (sent : D.Msg) : D.Live :=
  ⟨⟨flat, ν, fun _ _ => default⟩, 0, fun _ _ => none, 0, 0, v, sent, fun _ => none⟩

/-- The reply that the string `e` holds. -/
def reply (e : Z) : D.Msg := flat.keep 1 fun | .prog _ => e | _ => 0

variable {s : D.Real} {T : Tb D} {i : D.H} {ν : Fin 4 → Dg} {rid : D.Dg}

theorem step_join {y Q tb} (ht : s.table flat = tb) (hL : s.runs i 1 = .joining (run ν ⟨rid, []⟩ 0))
    (hy : y = ∑ j ∈ univ.erase i, tb.join rid j i)
    (h : ∀ s' m, m = (run ν ⟨rid, []⟩ 0).message tb i () 0 → Next s s' i (.live (run ν ⟨rid, []⟩ m)) → Q (.round m, s') T) :
    Ends (engine Y (.join i 1 y fun _ => ()) s) T Q := by
  subst ht
  refine ends_join (X := Y) hL rfl hy ?_
  rw [sending, if_pos (by exact last_eq.ge)]
  exact h _ _ rfl (next_put s i _ rfl rfl)

theorem step_reply {e sent Q} (hL : s.runs i 1 = .live (run ν ⟨rid, []⟩ sent))
    (h : ∀ d T' s', T' (.chain 1 rid e) = some d → Grows T T' →
      let L := run ν (View.snoc ⟨rid, []⟩ (reply e) (d.1, 0)) sent
      Next s s' i (.live L) → Q (.verdict fun w =>
        if i ∈ flat.preparers ∧ w ∈ flat.targets ∧ w ≠ i then L.toward Y (s.table flat) w i else 0, s') T') :
    Ends (engine Y (.reply i 1 e ()) s) T Q := by
  refine ends_reply (X := Y) hL rfl (fun _ => rfl) (show 0 < flat.last from last_eq.ge) rfl (fun x a o => ?_)
    (fun _ _ => trivial) fun d T' k g => ?_
  · cases x with
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | _ => cases o
  · rw [sending, if_neg (by exact last_eq.not_gt)]
    exact h d T' _ k g (next_put s i _ rfl rfl)

theorem step_verdict {y e d sent Q} (hL : s.runs i 1 = .live (run ν (View.snoc ⟨rid, []⟩ (reply e) d) sent))
    (hy : y (.odd ()) + (run ν (View.snoc ⟨rid, []⟩ (reply e) d) sent).toward Y (s.table flat) i i (.odd ()) = 0)
    (h : ∀ s', Next s s' i (.passed rid ((run ν (View.snoc ⟨rid, []⟩ (reply e) d) sent).result (s.table flat) i)) → Q ((), s') T) :
    Ends (engine Y (.verdict i 1 y) s) T Q :=
  ends_verdict (X := Y) hL (show 1 = flat.last from last_eq.symm) (fun _ k => by cases k)
    (fun c hc => by rw [mem_singleton.1 hc]; exact hy) (h _ (next_put s i _ rfl rfl))

/-- The messages of Verdict are pads only, and those of the honest holders cancel. -/
theorem toward_sum (t : D.Table) (e : Z) (g : D.Dg) (m₁ m₂ m₃ : D.Msg) (w : Fin 4) :
    let v := View.snoc ⟨rid, []⟩ (reply e) (g, 0)
    (run ν v m₁).toward Y (t.mix none₀) w 1 (.odd ()) + (run ν v m₂).toward Y (t.mix none₀) w 2 (.odd ()) +
      (run ν v m₃).toward Y (t.mix none₀) w 3 (.odd ()) = 0 := by
  intro v
  have ends : ∀ j, flat.ends w j = univ.erase j := fun j => by simp [Program.ends]
  have z : ∀ j, (t.mix none₀).verdict v.now w s(j, 0) (.odd ()) = 0 := fun j => by
    simp only [Table.mix]; rw [if_neg fun k => (quiet.1 k).2 rfl]; rfl
  have one (j m) : (run ν v m).toward Y (t.mix none₀) w j (.odd ()) =
      ∑ l ∈ univ.erase j, signed j l ((t.mix none₀).verdict v.now w s(j, l) (.odd ())) :=
    (if_pos (mem_singleton_self _)).trans ((congrArg₂ (· + ·) ((if_pos (mem_univ j)).trans (blinded_zero _ _ _ _ rfl))
      (congrArg (Finset.sum · _) (ends j))).trans (zero_add _))
  rw [one, one, one]
  exact cancel (fun a => (t.mix none₀).verdict v.now w a (.odd ())) z

/-- The two honest messages sum to the true reply. -/
theorem terms_sum (t : D.Table) : let u := t.mix none₀
    (run ν ⟨rid, []⟩ 0).message u 1 () 0 (.prog ()) + (run ν ⟨rid, []⟩ 0).message u 2 () 0 (.prog ()) =
      drawn (u.src rid) * drawn (u.src rid) - ∑ U, (u.src rid U).2 := NoRow.terms_sum (ν := ν) t

/-- The values that the points give at a pass. -/
theorem value_eq (u : D.Table) (e d m₁ m₂ b) :
    value ((run ν (View.snoc ⟨rid, []⟩ (reply e) d) m₁).result u 1) ((run ν (View.snoc ⟨rid, []⟩ (reply e) d) m₂).result u 2) b =
      if b then drawn (u.src rid) else ∑ U, (u.src rid U).2 + e := NoRow.value_eq (ν := ν) u e d m₁ m₂ b

theorem fits {x : Name} (priv address t) :
    Request.Fits (G := D) ⟨flat, x.salt, fun _ _ => x.source⟩ i (some (x.salt i)) priv address t :=
  ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩

theorem real (t : D.Table) : Runs (engine Y) attack (begin t) (fun _ => none) fun a _ _ => a := by
  refine runs_call.2 (ends_fix (X := Y) (runs_call.2 ?_))
  refine ends_draw (X := Y) (by decide) rfl fun a => runs_call.2 ?_
  refine ends_draw (X := Y) (by decide) rfl fun b => runs_call.2 ?_
  refine ends_draw (X := Y) (by decide) rfl fun c => runs_call.2 ?_
  dsimp only [begin]
  refine ends_start (X := Y) rfl (fits (x := name (some a) (some b) (some c)) _ _ _) fun rid T₁ k₁ _ => runs_call.2 ?_
  dsimp only
  refine ends_start (X := Y) rfl (fits (x := name (some a) (some b) (some c)) _ _ _) fun rid' T₂ k₂ g₂ => runs_call.2 ?_
  obtain rfl := g₂.eq k₁ k₂
  dsimp only
  refine ends_start (X := Y) rfl (fits (x := name (some a) (some b) (some c)) _ _ _) fun rid T₃ k₃ g₃ => runs_call.2 ?_
  obtain rfl := g₃.eq k₂ k₃
  dsimp only [mac, Option.map_some, Option.getD_some]
  rw [if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide)]
  refine step_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) (tb := t.mix none₀) rfl rfl
    (join_sum t (by decide) (by decide)) fun s₁ m₁ h₁ n₁ => runs_call.2 ?_
  have t₁ : s₁.table flat = t.mix none₀ := congrFun n₁.table _
  refine step_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) t₁ (n₁.other 2 (by decide))
    (join_sum t (by decide) (by decide)) fun s₂ m₂ h₂ n₂ => runs_call.2 ?_
  have t₂ : s₂.table flat = t.mix none₀ := (congrFun n₂.table _).trans t₁
  refine step_join (ν := (name (some a) (some b) (some c)).salt) (rid := rid) t₂
    ((n₂.other 3 (by decide)).trans (n₁.other 3 (by decide))) (join_sum t (by decide) (by decide))
    fun s₃ m₃ _ n₃ => runs_call.2 ?_
  have t₃ : s₃.table flat = t.mix none₀ := (congrFun n₃.table _).trans t₂
  have o₁ := (n₃.other 1 (by decide)).trans ((n₂.other 1 (by decide)).trans n₁.own)
  have o₂ := (n₃.other 2 (by decide)).trans n₂.own
  have he := (congrArg₂ (· + ·) (congrFun h₁ (.prog ())) (congrFun h₂ (.prog ()))).trans (terms_sum t)
  clear n₁ n₂ h₁ h₂
  dsimp only [term]
  generalize he' : m₁ (.prog ()) + m₂ (.prog ()) + 1 = e
  refine step_reply o₁ fun d T₄ s₄ k₄ _ n₄ => runs_call.2 ?_
  refine step_reply ((n₄.other 2 (by decide)).trans o₂) fun d' T₅ s₅ k₅ g₅ n₅ => runs_call.2 ?_
  obtain rfl := g₅.eq k₄ k₅
  refine step_reply ((n₅.other 3 (by decide)).trans ((n₄.other 3 (by decide)).trans n₃.own))
    fun d T₆ s₆ k₆ g₆ n₆ => runs_call.2 ?_
  obtain rfl := g₆.eq k₅ k₆
  have t₄ : s₄.table flat = t.mix none₀ := (congrFun n₄.table _).trans t₃
  have t₅ : s₅.table flat = t.mix none₀ := (congrFun n₅.table _).trans t₄
  have t₆ : s₆.table flat = t.mix none₀ := (congrFun n₆.table _).trans t₅
  dsimp only [toward]
  refine step_verdict ((n₆.other 1 (by decide)).trans ((n₅.other 1 (by decide)).trans n₄.own)) (by
    rw [Pi.add_apply, if_pos (by decide), if_pos (by decide), t₄, t₅, t₆, ← toward_sum t _ _ m₁ m₂ m₃ 1]; ring)
    fun s₇ n₇ => runs_call.2 ?_
  have t₇ : s₇.table flat = t.mix none₀ := (congrFun n₇.table _).trans t₆
  refine step_verdict ((n₇.other 2 (by decide)).trans ((n₆.other 2 (by decide)).trans n₅.own)) (by
    rw [Pi.add_apply, if_pos (by decide), if_pos (by decide), t₃, t₅, t₇, ← toward_sum t _ _ m₁ m₂ m₃ 2]; ring)
    fun s₈ n₈ => runs_call.2 ?_
  refine ends_result (X := Y) (runs_call.2 (ends_result (X := Y) (runs_pure.2 ?_)))
  dsimp only
  rw [n₈.own, n₈.other 1 (by decide), n₇.own, t₆, t₇]
  refine ⟨rid, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [value_eq, value_eq, ← he', he, if_neg Bool.false_ne_true, if_pos rfl]
  exact fun k => one_ne_zero (α := Z) (by linear_combination k)

/-! ## The functionality -/

/-- All starts so far gave the name `rid`, and each pass belongs to one of them. -/
def OnName (rid : D.Dg) (u : D.Func) : Prop := ∃ l : D.Log, Inv Y l u ∧ Stood u ∧
  (∀ i n out, u.stand i n = .passed out → ∃ x a r, l.Started i n x a r) ∧ ∀ i n x a r, l.Started i n x a r → r = rid

theorem OnName.move {u u' : D.Func} {T c a} (h : OnName rid u) (m : Move Y matching u T c a u')
    (hc : ∀ i x p r n, (⟨c, a⟩ : (c : D.Both) × Both.Ans D c) = ⟨.inl (.start i x p), some (r, n)⟩ → r = rid) : OnName rid u' := by
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨_, h₁.move h₂ m, h₂.move m, fun i n out k => ?_, fun i n x p r k => ?_⟩
  · suffices ∃ x p r, l.Started i n x p r from this.imp fun _ k => k.imp fun _ k => k.imp fun _ k => List.mem_cons_of_mem _ k
    have st : ∀ j m y, (∀ o, y = .passed o → ∃ x p r, l.Started j m x p r) → put u.stand j m y i n = .passed out →
        ∃ x p r, l.Started i n x p r := fun j m y a b => by
      rcases put_cases u.stand j m y i n with ⟨rfl, rfl, e⟩ | ⟨-, e⟩
      exacts [a _ (e.symm.trans b), h₃ _ _ _ (e.symm.trans b)]
    cases m with
    | start => exact st _ _ _ (fun _ k => by cases k) k
    | go => exact st _ _ _ (fun _ k => by cases k) k
    | enter => exact st _ _ _ (fun _ k => by cases k) k
    | fail => exact st _ _ _ (fun _ k => by cases k) k
    | pass j m g e got y r t B x e₁ =>
      exact st _ _ _ (fun _ _ => let ⟨x, p, k⟩ := h₁.back j m r (.inr ⟨t, e₁⟩); ⟨x, p, r, k⟩) k
    | _ => exact h₃ _ _ _ k
  · exact (List.mem_cons.1 k).elim (fun e => hc _ _ _ _ _ e.symm) (h₄ _ _ _ _ _)

theorem OnName.step {s s' c a} (h : OnName rid s.1) (m : Step Y matching s s' c a)
    (hc : ∀ i x p, c = .start i x p → ∃ b, HEq a (some (rid, b) : Option (D.Dg × (D.H → D.Mac)))) : OnName rid s'.1 := by
  have mv : ∀ {u}, OnName rid u.1 → Moves Y matching u s' → OnName rid s'.1 :=
    fun hu k => k.inv (fun _ _ _ _ _ h m => h.move m nofun) hu
  cases c with
  | store => exact h.move m.1 nofun
  | draw => exact h.move m.1 nofun
  | start i x p =>
    obtain ⟨b, _, m, -, k, e⟩ := m
    obtain ⟨y, hy⟩ := hc i x p rfl
    obtain rfl := eq_of_heq hy
    refine mv (h.move m fun _ _ _ r n k => ?_) k
    cases k
    exact (Option.some.inj e).symm
  | result => exact m.2 ▸ h
  | peek => exact m.2 ▸ h
  | join i n y f => exact mv (h.move (T := s.2) (.give i n f) fun _ _ _ _ _ k => by cases k) m
  | reply i n e y => exact mv (h.move (T := s.2) (.give i n fun _ => y) fun _ _ _ _ _ k => by cases k) m
  | _ => exact mv h m

/-- Two results give the drawn residue and its flat. -/
theorem OnName.squares {u : D.Func} (h : OnName rid u) {o₁ o₂} (e₁ : u.stand 1 1 = .passed o₁) (e₂ : u.stand 2 1 = .passed o₂) :
    value o₁ o₂ false = value o₁ o₂ true * value o₁ o₂ true := by
  obtain ⟨l, h₁, -, h₃, h₄⟩ := h
  have got : ∀ i o, u.stand i 1 = .passed o → ∃ C g z got p, Closed u rid C ∧ C.first = some (g, z) ∧
      o = C.result (u.streams C.req.prog rid) p rid i g got z := fun i o e => by
    obtain ⟨x, p, r, k⟩ := h₃ _ _ _ e
    obtain rfl := h₄ _ _ _ _ _ k
    obtain ⟨B, -, -, -, b⟩ := h₁.run _ _ _ _ _ k
    rw [e] at b
    obtain ⟨C, g, z, got, b⟩ := b
    exact ⟨C, g, z, got, p, b⟩
  obtain ⟨C, g, z, w, p, c, f, rfl⟩ := got _ _ e₁
  obtain ⟨C', g', z', w', p', c', f', rfl⟩ := got _ _ e₂
  obtain rfl := c.unique c'
  cases f.symm.trans f'
  obtain ⟨snd, par⟩ := h₁.sound c
  obtain ⟨n, ⟨P, salt, source⟩, car, las, priv, named, stage, given', terms, own, spoiled, first⟩ := C
  obtain rfl : flat = P := congrArg Request.prog (Option.some.inj par)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ stage from snd.2.1)
  have one (b) : value (Record.result ⟨n, ⟨flat, salt, source⟩, car, las, priv, named, r + 1, given', terms, own,
        spoiled, first⟩ (u.streams flat rid) p rid 1 g w z) (Record.result ⟨n, ⟨flat, salt, source⟩, car, las, priv,
        named, r + 1, given', terms, own, spoiled, first⟩ (u.streams flat rid) p' rid 2 g w' z) b =
      if b then drawn (u.streams flat rid) else drawn (u.streams flat rid) * drawn (u.streams flat rid) := by
    rw [value, sum_pair (by decide), if_pos rfl, if_neg (by decide)]
    refine Eq.trans ?_ ((sum_pair (by decide)).symm.trans ((Points.shares_fill (res.isSlot ()) Set.univ {0} _ (z () b)).interpolate
      (P := {1, 2}) (Set.subset_univ _) (by decide)))
    exact congrArg₂ (· + ·) (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (output_eq ..))
      (congrArg (fun v => _ * res.pts.fill _ _ v _ _) (output_eq ..))
  rw [one, one]
  rfl

theorem ideal (t) : Always Y matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  intro _ s₁ h₁ a s₂ h₂ b s₃ h₃ c s₄ h₄ m₁ s₅ h₅ m₂ s₆ h₆ m₃ s₇ h₇ _ s₈ h₈ _ s₉ h₉ _ s₁₀ h₁₀ _ s₁₁ h₁₁ _ s₁₂ h₁₂ _ s₁₃ h₁₃
    _ s₁₄ h₁₄ _ s₁₅ h₁₅ r₁ s₁₆ h₁₆ r₂ s₁₇ h₁₇
  rintro ⟨rid, o₁, o₂, n₁, n₂, n₃, rfl, rfl, ne⟩
  have i₀ : OnName rid (first t) := ⟨[], inv_first t, fun _ _ _ _ e => (by cases e), nofun, nofun⟩
  have st : ∀ {m : Option (D.Dg × (D.H → D.Mac))}, m.map Prod.fst = some rid →
      ∃ b, HEq m (some (rid, b) : Option (D.Dg × (D.H → D.Mac))) := fun k => by
    obtain ⟨⟨_, b⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨b, .rfl⟩
  have i₄ := (((OnName.step (s := (first t, fun _ => none)) i₀ h₁ nofun).step h₂ nofun).step h₃ nofun).step h₄ nofun
  have i₇ := ((i₄.step h₅ fun _ _ _ _ => st n₁).step h₆ fun _ _ _ _ => st n₂).step h₇ fun _ _ _ _ => st n₃
  have i₁₅ := (((((((i₇.step h₈ nofun).step h₉ nofun).step h₁₀ nofun).step h₁₁ nofun).step h₁₂ nofun).step h₁₃ nofun).step
    h₁₄ nofun).step h₁₅ nofun
  obtain ⟨k₁, rfl⟩ := h₁₆
  obtain ⟨k₂, -⟩ := h₁₇
  have out : ∀ {y : D.Stand} {o}, some o = outcome y → y = .passed o := fun {y o} k => by cases y <;> cases k; rfl
  exact ne (i₁₅.squares (out k₁) (out k₂))

theorem small : ∃ N : Counts, N.Bound attack ∧ bound Y N q 0 < 1 / 2 := by
  have calls : attack.Calls (fun _ => true) 40 := by
    iterate 17 refine ⟨by dsimp only; decide, fun _ => ?_⟩
    trivial
  refine ⟨⟨40, 40, 40, 40, 40⟩, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, ?_⟩
  simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
  rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
  norm_num

theorem not_const {G : Setting} {P : G.Program} (h : P.Fair) {r b} (e : P.coins r = fun _ => b) (b' : G.Coins) : b = b' := by
  have m := congrArg (fun p => b' ∈ p.support) (h.1 r)
  obtain ⟨_, -, k⟩ := (PMF.mem_support_map_iff _ _ _).1 (m.mpr (PMF.mem_support_uniformOfFintype _))
  rwa [e] at k

/-- **Uniform coins are needed.** The program is not fair and meets all rules once it takes the tuples. The event is sure in the
engine and never comes in any use of the functionality, at counts for which the bound is under one half. -/
theorem control : ¬ flat.Fair ∧ (tupled flat).Good (matching flat) Y ∧ (Setting.real Y).law attack True = 1 ∧
    (∀ S : Use D, (idealWith Y matching S).law attack True = 0) ∧ ∃ N : Counts, N.Bound attack ∧ bound Y N q 0 < 1 / 2 := by
  refine ⟨fun h => ?_, good, sure (X := Y) real, never ideal, small⟩
  exact zero_ne_one (α := Z) (congrArg (fun c : D.Coins => (c (.odd ())).2) (not_const (r := 1) (b := 0) h rfl 1))

/-- The theorem fails with no rule on coins. -/
theorem fails : ¬ RealizesUnfair := fun k => by
  obtain ⟨-, -, re, id, N, b, lt⟩ := control
  have a := k D ok Y matching (fun x y e => by
      obtain rfl := Option.some.inj e
      exact ⟨good, (NoRow.profile_ok.good x _ rfl).2⟩) (show 2 ≤ 5 by decide) (singleton_nonempty _) (Subset.refl _) q 0 (by decide)
    (fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge) (.inr fun x y e => by obtain rfl := Option.some.inj e; exact not_linked)
    _ attack N b
  have c := abs_apply_sub_le ((Setting.real Y).law attack) ((Setting.ideal Y matching).law attack) True
  rw [re, ← idealWith_own, id, idealWith_own] at c
  have := (c.trans a).trans_lt lt
  norm_num at this

end NoRow.Unfair
end SeedEngine.Witness
