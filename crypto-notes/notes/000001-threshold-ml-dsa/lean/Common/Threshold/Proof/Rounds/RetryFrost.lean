import Common.Threshold.Proof.Rounds.RetryTop
import Common.Threshold.Proof.Rounds.FrostControls
/-! # The premises of the claims on retries can be met -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
section General
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {g : (x : O) → RO x} {K : Coordinator S} {M : Model S}
/-- A goal that an invariant of the life makes false has chance 0. -/
theorem adv_zero_of_inv (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (win : ℕ → Goal S (List (Record S)))
    (Inv : K.Mem → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv K.fresh (fun _ => none) [] (start C r))
    (between : ∀ m l a b, Inv m a.1 l a.2 → Moves g K B.name M a b → Inv m b.1 l b.2)
    (session : ∀ m u l c t, Inv m u l c → Leads g K B.name M t l (K.lead c.log.pub B.name t m) (u, [], c) fun x z =>
      Inv x.2 z.1 (closing t l x.1 z) z.2.2)
    (last : ∀ m u l c, Inv m u l c → True ∉ (fixed g (win B.name l c)).support) : K.adv B M (.fixed g) C n win ≤ 0 := by
  rw [adv_fixed]
  refine ENNReal.toReal_mono ENNReal.zero_ne_top (mean_le _ fun r hr => ?_)
  refine (mean_life_le B (fun _ m u l c => if Inv m u l c then 0 else ⊤) (fun l c => fixed g (win B.name l c) True)
    (fun m u l c => ?_) (fun n m u l c p => ?_) n _ _ _ _ (start C r)).trans (if_pos (init r hr)).le <;> split_ifs with h
  · exact chance_le fun q => absurd q (last _ _ _ _ h)
  · exact le_top
  · refine mean_le _ fun y hy => ?_
    have pl := plays_of_guarded p u c y hy
    rw [← show y.2.log.pub = c.log.pub from pl.pub]
    exact ((session _ _ _ _ _ (Plays.keeps (I := fun a => Inv m a.1 l a.2) (between m l) pl h)).mono
      fun _ _ i => by simp only [if_pos i, le_refl]).value_le
  · exact le_top
theorem movedAway_fits : MovedAwayFits := by
  rintro τ O RO S link s w r c ⟨x, hx, hc, new, a, ⟨i, run, p₀, p, o, n, q⟩, pos, big⟩
  refine ⟨fun e => ⟨x, hx, hc, new, a, ⟨i, run, p₀, p, o, n, List.mem_cons_of_mem _ q⟩, pos, big.trans (card_le_card fun d hd => ?_)⟩,
    fun r' h P P' m e e' sub => ?_⟩
  · simp only [mem_filter] at hd ⊢
    refine ⟨hd.1, fun cl => ?_⟩
    obtain ⟨j, e₁, run, y, u, ⟨o, n, v⟩, ⟨x', o', n', v', k⟩, z⟩ := hd.2 ⟨cl.1, fun ⟨j, a, b⟩ => cl.2 ⟨j, a, List.mem_cons_of_mem _ b⟩⟩
    exact ⟨j, e₁, run, y, u, ⟨o, n, List.mem_cons_of_mem _ v⟩, ⟨x', o', n', List.mem_cons_of_mem _ v', k⟩, z⟩
  · rw [e] at hx; cases hx
    exact ⟨(h, P'), by rw [e']; rfl, sub hc, new, a, ⟨i, run, p₀, p, o, n, q⟩, pos, big⟩
theorem ever_only_le (B : Cheaters S) (C n) (Q : Task τ → Prop) (det : ∀ pub k m σ, NoDraw (S.verify pub k m σ))
    (P : ℕ → Log S → Record S → List (Record S) → Prop → Prop) :
    K.adv B M (.fixed g) C n (ever (only Q fun s => K.goal s M fun w r l d => pure (P s w r l d))) ≤
      K.adv B M (.fixed g) C n (ever fun s => K.goal s M fun w r l d => pure (P s w r l d)) := by
  simp only [adv_rest]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _)
    (mean_mono _ fun _ _ => mean_mono _ fun y _ => chance_le fun h => ?_)
  obtain ⟨l₀, a, w⟩ := ever_true h
  exact (fixed_true_of_support g (ever_sure a (Won.sure det (won_of_true det (only_true w).1)))).ge
theorem leaves_weaken {Q α : Type} {A : Q → Type} {P P' : α → Prop} {p : Prog Q A α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret => exact i _ h
  | draw q k ih | ask q k ih => exact fun b => ih b (h b)
theorem leaves_of_host {Q Q' α σ : Type} {A : Q → Type} {A' : Q' → Type} {P : α → Prop} {p : Prog Q A α} (h : Leaves P p)
    (H : (x : Q) → σ → Prog Q' A' (A x × σ)) (z : σ) : Leaves (P ·.1) (p.serve H z) := by
  induction p generalizing z with
  | ret => exact h
  | draw q k ih => exact fun b => ih b (h b) z
  | ask x k ih => exact leaves_bind _ _ (leaves_all _ fun r => ih _ (h _) _)
theorem tries_key {need : Need τ} {R pub s} (h : ∀ t m, Leaves (·.1.key = none) (K.lead pub s t m)) (j t z) :
    Leaves (·.1.key = none) (K.tries need R pub s j t z) := by
  induction j generalizing t z with
  | zero => rfl
  | succ j ih =>
    rw [Coordinator.tries]
    refine leaves_bind _ _ (leaves_weaken (leaves_of_host (h ..) _ _) fun x hx => leaves_bind _ _ (leaves_all _ fun y => ?_))
    cases y; exacts [hx, ih ..]
theorem life_key (B : Cheaters S) {pub} (h : ∀ s t m, Leaves (·.1.key = none) (K.lead pub s t m)) (n m b u l)
    (hl : ∀ q ∈ l, q.verdict.key = none) : Leaves (∀ q ∈ ·, q.verdict.key = none) (K.life B pub n m b u l) := by
  induction n generalizing m b u l with
  | zero => exact hl
  | succ n ih =>
    rw [Coordinator.life]
    refine leaves_bind _ _ (leaves_all _ fun y => leaves_bind _ _ (leaves_weaken (leaves_of_host (h ..) _ _) fun x hx => ?_))
    exact ih _ _ _ _ (List.forall_mem_cons.2 ⟨hx, hl⟩)
end General

namespace Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash F G N → F} {s : ℕ}
variable (g s) in
/-- At each later log the findings of the session stand on authentic links, and with no finding the session is done. -/
def Lasts (rule : Log (scheme Φ) → Fin N → ℕ → Command (types F G N) ⊕ Empty → Prop) (w : Log (scheme Φ)) (r : Record (scheme Φ)) (l : List (Record (scheme Φ))) : Prop :=
  ∀ w' : Log (scheme Φ), w'.pub = w.pub → w.events <:+ w'.events → Authentic w' (r :: l) →
    (∀ f ∈ r.verdict.found, (coordinator Φ).Stands s w' r l 1 f) ∧
    (r.task.Safe (model Φ id rule) w' → (coordinator Φ).Due w'.pub r.task → r.task.Has {} → r.verdict.found = [] →
      Sure (R := fun _ => F) g ((coordinator Φ).done s (model Φ id rule) w' r l))
theorem Ends.lasts {rule t l p k₀ v k z} (h : Ends (Φ := Φ) g s t l p k₀ v k z) (keyless : ∀ q ∈ l, q.verdict.key = none) :
    Lasts g s rule z.2.2.log ⟨t, z.2.1, v⟩ l := by
  refine fun w' pe suf links => ⟨fun f hf => ?_, fun safe due has nil d hd => ?_⟩
  · obtain ⟨c, hc, e, q⟩ := h.found f hf
    refine ⟨by simpa [e] using hc, by simp [e], c, by simp [e], or_iff_not_imp_left.2 fun cl => ?_⟩
    rw [not_not] at cl
    rcases q with ⟨a, f', m, b, -, n⟩ | ⟨a, x, P, m, rfl, ne⟩ | ⟨-, q⟩
    · exact ⟨a, fun rd => rd.2 (.inl ⟨f', m, b, fun kept => clean_iff.1 cl (suf.subset (n kept))⟩)⟩
    · refine ⟨a, fun ⟨able, _⟩ => ne ?_⟩
      have := (holds_iff keyless).1 (able.2.1 (x, P) rfl (parties_sign.le hc))
      rwa [pe, h.regular.pub] at this
    · exact absurd (fun f' m (a : f'.card = c) => links f' m (a ▸ cl)) q
  · cases t with
    | prepare => simpa [Coordinator.done] using hd
    | sign x P m =>
      obtain ⟨y, hy, ok⟩ := h.signs x P m rfl (by simpa using has.1 (x, P) rfl) (Nat.zero_lt_of_lt (safe.2.2 (x, P) rfl).1.1) nil
      simp only [Coordinator.done, Option.mem_def.1 hy, Option.elim, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hd
      exact hd ▸ ok
    | _ => exact due.2.2.elim
theorem repeatable : (coordinator Φ).Repeatable := by
  refine ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ => id⟩
  generalize (coordinator Φ).lead _ _ _ _ = p
  induction p with
  | ret => trivial
  | draw q k ih => exact ih
  | ask x k ih =>
    cases x with
    | net x => exact x.elim
    | _ => exact ⟨le_rfl, ih⟩
theorem ever_zero (rule) (B : Cheaters (scheme Φ)) (free : Free B.name rule) (C n)
    (P : ℕ → Log (scheme Φ) → Record (scheme Φ) → List (Record (scheme Φ)) → Prop → Prop)
    (h : ∀ w r l, Lasts g B.name rule w r l → ¬ Won (RO := fun _ => F) g (coordinator Φ) (model Φ id rule) B.name (P B.name) w (r :: l)) :
    (coordinator Φ).adv B (model Φ id rule) (.fixed g) C n
      (ever fun s => (coordinator Φ).goal s (model Φ id rule) fun w r l d => pure (P s w r l d)) ≤ 0 := by
  have grow : ∀ {w w' : Log (scheme Φ)} {r l}, w'.pub = w.pub → w.events <:+ w'.events → Lasts g B.name rule w r l →
      Lasts g B.name rule w' r l := fun a b q w'' a' b' => q w'' (a'.trans a) (b.trans b')
  refine adv_zero_of_inv (g := g) B C n _ (fun k u l c => (∃ p, Regular Φ g p c) ∧
    Settled (coordinator Φ) B.name (l.flatMap (·.frames)) u c ∧ Booked B.name k (l.flatMap (·.frames)) ∧
      (∀ q ∈ l, q.verdict.key = none) ∧ ∀ r l', r :: l' <:+ l → Lasts g B.name rule c.log r l')
    (fun r hr => ⟨Regular.start C hr, Settled.start C r, ⟨nofun, nofun⟩, nofun, fun _ _ q => by simp at q⟩)
    (fun m l a b ⟨⟨p, x⟩, y, z, v, w⟩ mv => ⟨⟨p, x.moves mv⟩, y.moves mv, z, v, fun r l' q => grow mv.pub mv.suffix (w r l' q)⟩) ?_ ?_
  · rintro m u l c t ⟨⟨p, x⟩, y, z, v, w⟩
    have later := leads_inv (g := g) (K := coordinator Φ) (s := B.name) (M := model Φ id rule) (t := t) (l := l)
      (I := fun z => z.2.2.log.pub = c.log.pub ∧ c.log.events <:+ z.2.2.log.events)
      (fun _ _ _ _ _ a p => ⟨p.pub.trans a.1, a.2.trans p.suffix⟩) (fun _ x => x.elim)
      ((coordinator Φ).lead c.log.pub B.name t m) (u, [], c) ⟨rfl, List.suffix_rfl⟩
    refine ((leads_session (M := model Φ id rule) free x y z).and later).mono fun _ _ ⟨e, a, b⟩ =>
      ⟨⟨p, e.regular⟩, e.settled, e.book, fun q hq => ?_, fun r l' q => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      exacts [e.keyless, v q hq]
    · rcases List.suffix_cons_iff.1 q with q | q
      · cases q; exact e.lasts v
      · exact grow a b (w r l' q)
  · rintro m u l c ⟨-, -, -, -, w⟩ q
    obtain ⟨l', a, b⟩ := ever_true q
    have := won_of_true (repeatable (Φ := Φ)).verify b
    cases l' with
    | nil => exact this
    | cons r l' => exact h _ _ _ (w r l' a) this
theorem ever_framed (rule) (B : Cheaters (scheme Φ)) (free : Free B.name rule) (C n) :
    (coordinator Φ).adv B (model Φ id rule) (.fixed g) C n (ever ((coordinator Φ).framed (model Φ id rule) 1)) ≤ 0 := by
  refine ever_zero rule B free C n (fun s w r l _ => ∃ f ∈ r.verdict.found, ¬ (coordinator Φ).Stands s w r l 1 f) ?_
  rintro w r l a ⟨-, links, f, hf, q⟩
  exact q ((a w rfl List.suffix_rfl (links trivial)).1 f hf)
theorem ever_unexplained (rule) (B : Cheaters (scheme Φ)) (free : Free B.name rule) (C n) :
    (coordinator Φ).adv B (model Φ id rule) (.fixed g) C n (ever ((coordinator Φ).unexplained (model Φ id rule) {} 1)) ≤ 0 := by
  refine ever_zero rule B free C n (fun s w r l done => (coordinator Φ).Due w.pub r.task ∧ r.task.Has {} ∧
    ¬ done ∧ ∀ f ∈ r.verdict.found, ¬ (coordinator Φ).Stands s w r l 1 f) ?_
  rintro w r l a ⟨safe, links, due, has, nd, q⟩
  obtain ⟨x, y⟩ := a w rfl List.suffix_rfl (links trivial)
  cases hv : r.verdict.found with
  | nil => exact nd (y safe due has hv)
  | cons f fs => exact q f (hv ▸ List.mem_cons_self) (x f (hv ▸ List.mem_cons_self))
theorem stalled_small (rule) (B : Cheaters (scheme Φ)) (C n) : let K := (coordinator Φ).retry {} (N - Φ.T + 1); let M := model Φ id rule
    K.adv B M (.fixed g) C n (K.stalled M {}) ≤ K.adv B M (.fixed g) C n (only (·.Small {} (N - Φ.T + 1)) (K.stalled M {})) := by
  intro K M
  simp only [adv_rest]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _)
    (mean_mono _ fun _ _ => mean_mono _ fun y hy => chance_le fun h => ?_)
  have none := leaves_served (life_key (K := K) B (fun s t k => tries_key (keyless _ s) _ _ _) n K.fresh _ _ [] fun _ q => absurd q List.not_mem_nil) _ _ y hy
  have won := won_of_true (repeatable (Φ := Φ)).verify h
  refine (fixed_true_of_support g (only_sure (Won.sure (repeatable (Φ := Φ)).verify won) ?_)).ge
  obtain ⟨_ | ⟨⟨t, rs, v⟩, l⟩, c⟩ := y
  · exact won.elim
  refine ⟨_, rfl, ?_⟩
  cases t with
  | sign x P m =>
    obtain ⟨safe, -, -, has, -⟩ := won
    have big := has.1 (x, P) rfl
    obtain ⟨d, hd⟩ := card_pos.1 ((Nat.zero_lt_of_lt (safe.2.2 (x, P) rfl).1.1).trans_le big)
    simp only [mem_filter] at hd
    obtain rfl : x = Φ.holding c.log.pub.1 := (holds_iff fun q a => none q (List.mem_cons_of_mem _ a)).1 (hd.2.1.2.1 (x, P) rfl hd.1)
    have a := card_le_univ P
    rw [Fintype.card_fin] at a
    show #P < Φ.T + (N - Φ.T + 1)
    omega
  | _ => trivial
theorem retries : FrostRetries := by
  intro F G _ _ _ N Φ
  have main : ∀ rule (B : Cheaters (scheme Φ)) C n, Free B.name rule → FixedAndRandom fun E =>
      ((coordinator Φ).retry {} (N - Φ.T + 1)).adv B (model Φ id rule) E C n
        (((coordinator Φ).retry {} (N - Φ.T + 1)).stalled (model Φ id rule) {}) = 0 := fun rule B C n free => by
    refine (fixedAndRandom_le _ (ε := 0) fun g => ?_).imp fun E q => le_antisymm q (Env.pr_nonneg _ _)
    have a := (ever_only_le _ C _ (·.isSign) repeatable.verify _).trans
      (ever_framed (g := g) rule ((coordinator Φ).inner B {} (N - Φ.T + 1) n) free C (n * (N - Φ.T + 1)))
    have b := (ever_only_le _ C _ (·.isSign) repeatable.verify _).trans
      (ever_unexplained (g := g) rule ((coordinator Φ).inner B {} (N - Φ.T + 1) n) free C (n * (N - Φ.T + 1)))
    exact (stalled_small rule B C n).trans
      ((retry_fixed (g := g) (M := model Φ id rule) C n _ repeatable (Nat.succ_pos _)).trans (add_nonpos a b))
  refine ⟨main, fun keep => inForm _ (by simp [Aim.needs]) (fun pub s t k => tries_key (keyless pub s) _ _ _) fun B C n =>
    (main _ B C n fun _ _ _ _ _ => trivial).imp fun _ h => by simp [Aim.goal, h],
    retry_rounds _ _ _ 2 fun pub s t m => (twoRounds F G N Φ pub s t m).1⟩
theorem sumPremises : SumPremisesMet := by
  intro F G _ _ _ N Φ
  refine ⟨repeatable, fun i run x n s => ?_, fun _ _ => id, id, fun _ _ _ _ _ => id⟩
  dsimp only
  split
  · split_ifs
    · exact leaves_map _ _ (leaves_all _ fun _ k => by simp)
    · intro k; simp
  · intro k; simp
end Frost
end Common.Threshold.Rounds
