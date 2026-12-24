import Gyre.Records.Proof.RelabelLink
import Gyre.Records.Proof.ScrubNear
/-! # The tables of game 3 may be read at translated places -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask rowsOf dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {f : Full p π} {T U : Big p π} {u : Full p π × Big p π}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

def Opened (m : Mem p π) : Prop := ∀ n ∈ m.opened, ∃ x, m.state.procs[n]? = some x ∧ x.members.isSome
variable (g keys enc z ω Γ H E) in
def HL (x : In p π ⊕ Move p π) (t : Mem p π × Big p π) : PMF (Two In.Out (fun _ => Sent p π) x × Mem p π × Big p π) :=
  (LL g (host 3 z keys ω enc Γ H E x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)
variable (g keys enc z ω Γ H E) in
def HR (x : In p π ⊕ Move p π) (u : Full p π × Big p π) : PMF (Two In.Out (fun _ => Sent p π) x × Full p π × Big p π) :=
  (lawWith (hostG g) (hostDeep z keys ω enc Γ H E x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
def shows : Move p π → Bool | .disclose .. => true | _ => false
def endL (m : Mem p π) (mv : Move p π) (y : (Sent p π × State p π) × Book p.N π) : Sent p π × Mem p π :=
  (y.1.1, { m with state := y.1.2, book := y.2, opened := if shows mv ∧ y.1.1.keys ≠ [] then mv.proc :: m.opened else m.opened })
def ending (ω : Coins p) (mv : Move p π) (y : Sent p π × Full p π) : Sent p π × Full p π :=
  (y.1, if shows mv ∧ y.1.keys ≠ [] then { y.2 with
    shadow.opened := mv.proc :: y.2.shadow.opened
    shadow.known := update y.2.shadow.known mv.proc fun l => some (Records.pointsAt ω y.2.shadow mv.proc l) } else y.2)
variable (Γ H E) in
/-- The memory of game 4 in which a move runs. -/
abbrev notes (f : Full p π) (mv : Move p π) : Full p π := { f with gifts := noted Γ H E f.shadow.state f.gifts mv }
theorem hostDeep_eq (mv : Move p π) (hm : ∀ n M e a b, mv = .deal n M e a b → f.shadow.state.procs[n]? = none) :
    hostDeep z keys ω enc Γ H E (.inr mv) f = deep (do
      ahead mv
      let (o, t) ← trueRun z (widthOf Γ H E) ω (notes Γ H E f mv).gifts
        (drive enc Γ H E (strict 3 (notes Γ H E f mv).mem mv) (notes Γ H E f mv).shadow.state)
      modify fun s => { s with state := t }
      pure o) (notes Γ H E f mv) >>= fun y => pure (ending ω mv y) := by
  unfold hostDeep; dsimp only; split
  · next hx => exact absurd ((hm _ _ _ _ _ rfl).symm.trans hx) (by simp)
  · refine congrArg (_ >>= ·) (funext fun y => ?_); cases ‹Move p π› <;> rfl
theorem adds_drive {wd gf} (mv : Move p π) (c : Code p π (Sent p π × State p π)) : Gains (do
    ahead mv
    let (o, t) ← trueRun z wd ω gf c
    modify fun s => { s with state := t }
    pure o) := by
  unfold ahead
  repeat' first
    | exact .change fun _ => Gains.refl _
    | with_reducible first
      | exact .pure _ | exact .get | exact .trueRun .. | exact (Gains'.task _).run | exact (Gains'.view ..).run | apply Gains.map
      | apply Gains.bind | exact (Gains'.bind (.batch _) fun _ => .bind (.view ..) fun _ => .pure _).run | intro _
    | split
theorem worse_stays (x) (u : Full p π × Big p π) (h : Worse u) : ∀ r ∈ (HR g keys enc z ω Γ H E x u).support, Worse r.2 := by
  have base {α : Type} {c : Sim p π α} {u} (h : Worse u) (ad : Gains c) : ∀ r ∈ (RR g c u).support, Worse r.2 := fun r hr =>
    h.imp (fun h => (RR_leaves (ad.out _) r hr).2.1 ▸ h) fun h => over_stays ad h r hr
  cases x with
  | inl x => exact base h (.read ..)
  | inr mv =>
    intro r hr
    by_cases c : ∃ n M e a b x, mv = .deal n M e a b ∧ u.1.shadow.state.procs[n]? = some x
    · obtain ⟨n, M, e, a, b, x, rfl, hx⟩ := c
      simp only [HR, hostDeep, Move.proc, hx] at hr
      rw [dealDeep_eq, deep_then] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have := base h (.bind (.lift _) fun c => .bind (.run ..) fun _ => .elim _ (.pure _) (adds_rest n x M e c)) y hy
      obtain ⟨_ | _, _⟩ := y
      exacts [this, this.imp .inl id]
    · rw [HR, hostDeep_eq mv fun n M e a b d => by
        by_contra k; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 k; exact c ⟨n, M, e, a, b, x, d, hx⟩,
        deep_then (u := (notes Γ H E u.1 mv, u.2))] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have : Worse y.2 := base (u := (notes Γ H E u.1 mv, u.2)) h (adds_drive mv _) y hy
      unfold ending; dsimp only; split_ifs <;> exact this
theorem drive_keys {s : State p π} {n τ} : Leaves (fun r => r.1.keys ≠ [] → ∃ x, s.procs[n]? = some x ∧ x.members.isSome)
    (drive enc Γ H E (.disclose n τ) s) := by
  cases e : s.procs[n]? with
  | none => simp only [drive, Move.proc, e]; exact fun h => (h rfl).elim
  | some x =>
    simp only [drive, Move.proc, e]
    cases e' : x.members with
    | none => exact fun h => (h rfl).elim
    | some M => exact Gains.imp (leaves_true _) fun _ _ _ => ⟨x, rfl, by simp [e']⟩
theorem link_step [Countable π.kem.EK] (rows : p.rows ≤ 2 ^ 24) (inj : Injective enc) (x) (t : Mem p π × Big p π) (u)
    (h : Link g (widthOf Γ H E) keys enc z ω t u ∧ Opened t.1 ∧ u.1.gifts = t.1.gifts) :
    Coupled (fun r r' => Worse r'.2 ∨ r.1 = r'.1 ∧ True ∧ Link g (widthOf Γ H E) keys enc z ω r.2 r'.2 ∧ Opened r.2.1 ∧
      r'.2.1.gifts = r.2.1.gifts) 1 0 (HL g keys enc z ω Γ H E x t) (HR g keys enc z ω Γ H E x u) := by
  obtain ⟨m, T⟩ := t
  obtain ⟨h, op, gf⟩ := h
  have hs : m.state = u.1.shadow.state := h.side.state
  have keep {s' : State p π} (gr : Grows m.state s') : ∀ n ∈ m.opened, ∃ x, s'.procs[n]? = some x ∧ x.members.isSome := fun n hn => by
    obtain ⟨x, hx, hM⟩ := op n hn
    obtain ⟨y, hy, k⟩ := gr _ _ hx
    exact ⟨y, hy, by rw [(k.dealt hM).1]; exact hM⟩
  cases x with
  | inl x =>
    rw [HL, host, LL_map, PMF.map_comp, show HR g keys enc z ω Γ H E (.inl x) u = RR g (read z (widthOf Γ H E) False x) u from rfl, ← PMF.map_id (RR ..)]
    refine Coupled.map ((coupled_supp (rd_adversary h.st h.side x)).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨o | ⟨e, a⟩, -, hr⟩
    · exact .inl (.inr o)
    · exact .inr ⟨e, trivial, ⟨by rw [id, a.grown.eq]; exact h.book, h.side.grown a.grown, good_move h.good, a.grown.listed,
        h.trs.wider a.grown.wider, fun b hb => (h.given b hb).wider a.grown.wider, a.tabs⟩, op, (RR_gifts _ hr).trans gf⟩
  | inr mv =>
    rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨n, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · rw [HL, HR, eq, ← PMF.map_id (PMF.map _ (lawWith ..))]
      simp only [hostDeep, Move.proc, ← hs, hx]
      refine Coupled.map ((coupled_supp (link_deal rows inj h hx (fun c hn => ?_) M e a b)).mono ?_ le_rfl le_rfl)
      · obtain ⟨y, hy, k⟩ := op n hn; cases hx.symm.trans hy; simp [c] at k
      · rintro r r' ⟨o | ⟨e1, l, e2, e3, gr⟩, -, hr⟩
        · exact .inl o
        refine .inr ⟨e1, trivial, l, fun n hn => keep gr n (e2 ▸ hn), Eq.trans ?_ (gf.trans e3.symm)⟩
        rw [dealDeep_eq, deep_then] at hr
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        have := RR_gifts y hy
        obtain ⟨_ | _, _⟩ := y <;> exact this
    · have eq' : host 3 z keys ω enc Γ H E (.inr mv) m = endL (noting Γ H E m mv) mv <$> inside 3 z keys (noting Γ H E m mv)
          (drive enc Γ H E (strict 3 (noting Γ H E m mv) mv) (noting Γ H E m mv).state) := (eq 3 ω).trans (by cases mv <;> rfl)
      have gf' : (notes Γ H E u.1 mv).gifts = (noting Γ H E m mv).gifts := by dsimp only; rw [gf, hs]
      have h' : Link g (widthOf Γ H E) keys enc z ω (noting Γ H E m mv, T) (notes Γ H E u.1 mv, u.2) :=
        ⟨h.book, ⟨h.side.state, h.side.opened, h.side.fine, h.side.dealt⟩, good_move h.good, h.listed, h.trs, h.given, h.tabs⟩
      rw [HL, HR, eq', hostDeep_eq mv (hs ▸ hm), deep_then (u := (notes Γ H E u.1 mv, u.2)), LL_map, PMF.map_comp, gf']
      refine Coupled.map ((coupled_supp (link_drive inj h' mv hm)).mono ?_ le_rfl le_rfl)
      rintro ⟨⟨⟨o, t⟩, b⟩, T'⟩ ⟨_, v, U'⟩ ⟨o' | ⟨rfl, -, ⟨Y, mo⟩, l⟩, hr, hr'⟩
      · exact .inl (.inr (by unfold ending; dsimp only; split_ifs <;> exact o'))
      have gf'' : v.gifts = (noting Γ H E m mv).gifts := (RR_gifts _ hr').trans gf'
      unfold ending endL
      dsimp only [comp]
      split_ifs with c
      swap
      · exact .inr ⟨rfl, trivial, l, keep mo.grows, gf''⟩
      have st : t = v.shadow.state := l.side.state
      refine .inr ⟨rfl, trivial, ⟨l.book, ⟨st, congrArg _ l.side.opened, l.side.fine, fun sid i w hw k => ?_⟩, good_move l.good, l.listed,
        l.trs.wider ⟨List.prefix_refl _, fun _ _ _ h => h⟩, fun b hb => (l.given b hb).wider ⟨List.prefix_refl _, fun _ _ _ h => h⟩,
        l.tabs.widen ⟨List.prefix_refl _, fun _ _ _ h => h⟩ rfl fun _ => id⟩, fun n hn => ?_, gf''⟩
      · refine ⟨(l.side.dealt _ _ _ hw k).1, ?_⟩
        by_cases e : w.1 = mv.proc
        · obtain ⟨-, g2, -, g4, g5⟩ := dealer_iff.1 hw
          obtain ⟨M, hM, e'⟩ := Option.map_eq_some_iff.1 g5
          have pa : Records.pointsAt ω v.shadow w.1 k = pointsAt ω sid w.1 k := by
            rw [Records.pointsAt, ← st, show t.procs[w.1]? = some w.2 from g2]; simp only [hM, g4, e', Option.map_some, Option.getD_some]; rfl
          simp only [← e, update_self, List.mem_cons, true_or, or_true, if_true, pa]
        · simp only [update_of_ne e, List.mem_cons, e, false_or]; exact (l.side.dealt _ _ _ hw k).2
      · rcases List.mem_cons.1 hn with rfl | hn
        swap; · exact keep mo.grows n hn
        obtain ⟨n, τ, rfl⟩ : ∃ n τ, mv = .disclose n τ := by cases mv <;> first | exact ⟨_, _, rfl⟩ | cases c.1
        obtain ⟨τ', e⟩ : ∃ τ', strict 3 (noting Γ H E m (.disclose n τ)) (.disclose n τ) = .disclose n τ' := by
          unfold strict sieve; repeat' split
          all_goals first | exact ⟨_, rfl⟩ | simp_all
        rw [LL_inside, e] at hr
        obtain ⟨y, hy, e'⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨x, hx, hM⟩ := lawWith_leaves drive_keys _ y hy (by rw [(Prod.mk.inj (Prod.mk.inj e').1).1]; exact c.2)
        obtain ⟨y, hy, k⟩ := mo.grows _ _ hx
        exact ⟨y, hy, by rw [(k.dealt hM).1]; exact hM⟩
theorem deep_eq (𝒜 : Adversary p π) (φ) : deepChance enc Γ H E 𝒜 φ = (mean (Env.closed.law (seeds π)) fun z =>
    mean (unif (Fin p.procs → Party p → Key)) fun keys => mean (unif (Coins p)) fun ω => mean (lazy Index.law
      ((𝒜 z.public).serve (hostDeep z (nth keys) ω enc Γ H E) .start) fun _ => none) fun y => Common.ind (z.Apart ∧ φ y.1 y.2)).toReal := by
  unfold deepChance
  rw [Env.pr_eq_mean, Env.mean_law]
  refine congrArg _ (congrArg _ (funext fun s => ?_))
  rw [mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  simp only [mean_lawWith_sample_seq, mean_lawWith_pure, Env.law_random]
instance (x : Index p π) : Countable x.Out := by rcases x with (x | x) | x | x <;> first | infer_instance | (cases x <;> infer_instance)
theorem path_all {Q : Type} {R : Q → Type} (c : Prog Q R α) : Path (fun _ => True) (fun _ _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem relabels (Γ : Suite) : Relabels Γ := fun p π enc H E 𝒜 NG N Q a ⟨_, rows, _, cnt, inj, _⟩ => by
  dsimp only
  rw [wins_eq, deep_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    (mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_)
  have e (c : Tabs p π ((Label p π × Bytes × Sig) × Mem p π)) (φ) : val c φ (fun _ => none) =
      mean (lazy Index.law (c.via fun a => call (R := Index.Out) (.inl a)) fun _ => none) φ := by
    rw [lazy_inl, lazy_eq_lawWith, mean_map, show (fun a => Index.law (.inl a : Index p π)) = laws by funext a; cases a <;> rfl]; rfl
  by_cases ap : z.Apart
  swap; · simp [winsAt, val, ap]
  rw [winsAt, e]
  refine lazy_le_of_mixed Index.law Plain _ _ _ _ fun g => ?_
  rw [via_serve, mean_lawWith_serve, mean_lawWith_serve]
  have := Path.couples_bad (Rel := fun t u => Link g (widthOf Γ H E) (nth keys) enc z ω t u ∧ Opened t.1 ∧ u.1.gifts = t.1.gifts) (Bad := Worse)
    (worse_stays (Γ := Γ) (H := H) (E := E)) (fun x t u _ h => link_step rows inj x t u h) (path_all (𝒜 z.public))
    (s := (Mem.first, fun _ => none)) (t := (.start, fun _ => none))
    ⟨⟨rfl, ⟨rfl, rfl, Fine.first _, fun _ _ _ h => by simp [Mem.first, State.dealer] at h⟩,
      good_start ap rfl, fun n x h => by simp [Full.start] at h,
      ⟨fun n x h => by simp [Mem.first] at h, fun _ h => by cases h⟩, fun _ h => (by cases h),
      fun _ => none, fun _ _ h => (by cases h), fun _ h => (h rfl).elim, fun _ _ => rfl, fun _ h => (h rfl).elim⟩, fun _ h => (by cases h), rfl⟩
  refine (this _ _ (fun _ => ind_le_one _) fun r r' h => ind_mono fun w => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rcases h with h | ⟨e1, -, l, -⟩
  · exact ⟨ap, .inr (h.imp id .inl)⟩
  · exact ⟨ap, .inl (by rw [← e1, ← l.side.state]; exact w.2)⟩
end Gyre.Records.Shape
