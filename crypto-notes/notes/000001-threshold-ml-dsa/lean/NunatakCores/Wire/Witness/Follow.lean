import NunatakCores.Wire.All.Proof.Top
import NunatakCores.Wire.Witness.Rings
import NunatakCores.Witness.Reach
/-! # A network that adds the messages up gets all that the ideal steps give -/
noncomputable section
namespace NunatakCores.Wire.Witness
open Classical Finset Function Common Common.KeyOnly All
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ} {α : Type}
variable {k : Γ.Party → R.Keys} {s s' : Base p Γ} {L : Links p R}

variable (p R) in
abbrev Sums := (l : Label p) → l.Msg R
def added (S : Sums p R) : Option (Message p R) → Sums p R
  | some m => update S m.1 (S m.1 + m.2)
  | none => S
/-- A sum of the last step, read in `[-32, M - 32)`. -/
def read (y : Vec 5 (ZMod R.modulus)) : Vec 5 ℤ := fun i => (y i + 32).val - 32
/-- All points that are named are zero. At the last act of a signer on true values the reply is the sum of the tags toward it, and after the
last release the sum of the releases shows. -/
def pass : (x : Call p Γ) → Book p Γ × Sums p R → Wire.Player p R (x.Reply × Book p Γ × Sums p R)
  | .act n (.finish i j ψ), (B, S) => match waits B (n, i) j, B.requests[n]? with
    | some v, some r => if (∀ l ∈ Γ.honest r.crew, B.opens (n, i) p.slots l = some v) ∧ (v.top, v.low, ψ) = B.truth (n, i) then
        (fun o => let S := added S o.1.2
          (o.1.1.map fun _ => if Passes p ψ ∧ ∀ l ∈ Γ.honest r.crew, l ∈ o.2.sent (n, i) then some (read (S (.release (n, i) v ψ))) else none, o.2, S)) <$>
          ask (.act n (.finish i j ψ)) { reply := (S (.nonce (n, i) v)).2 j }
      else pure (none, B, S)
    | _, _ => pure (none, B, S)
  | x, (_, S) => (fun o => (o.1.1, o.2, added S o.1.2)) <$> ask x
def passes : (x : Bytes ⊕ Call p Γ) → Book p Γ × Sums p R → Wire.Player p R (Two (fun _ => Out) Call.Reply x × Book p Γ × Sums p R)
  | .inl x, t => (·, t) <$> call (R := Two (fun _ => Out) Wire.Move.Shows) (.inl x)
  | .inr x, t => pass x t
variable (R) in
/-- A network of `Statement.Signers` as a player on messages. -/
def follow (A : Network p Γ α) : Wire.Player p R α := Prod.fst <$> A.serve passes ({}, 0)

theorem read_cast (h : 72 ≤ R.modulus) {x : Draw p} (hx : Short x.masks) : read (R := R) (fun i => (x.release i : ZMod R.modulus)) = x.release := by
  funext i
  have a := abs_le.1 ((size_le_iff_abs.1 hx.1) i)
  have b := ZMod.val_lt (x.items.1.u i)
  have e : ((x.release i : ZMod R.modulus) + 32) = ((x.release i + 32).toNat : ℕ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by simp only [Draw.release]; omega)]; push_cast; rfl
  simp only [read, e]
  rw [ZMod.val_natCast_of_lt (by simp only [Draw.release]; omega), Int.toNat_of_nonneg (by simp only [Draw.release]; omega)]; ring
theorem runs_short {Φ : α → Seen p → Vault p → Prop} {c : Adversary p α} {s V} (h : Runs Q g key Φ c s V) (w : ∀ a, Short (V.masks a)) :
    Runs Q g key (fun _ _ V' => ∀ a, Short (V'.masks a)) c s V := by
  induction c generalizing s V with
  | ret a => exact w
  | draw q f ih => exact fun b => ih b (h b) w
  | ask x f ih => cases x with
    | inl x => exact ih _ h w
    | inr x =>
      refine ⟨h.1, fun r hr => ih _ (h.2 r hr) ?_⟩
      cases x with
      | key | showNonce | showBlock | spoil | release => rwa [(PMF.mem_support_pure_iff _ _).1 hr]
      | low | resp | nonce | block => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact w
      | settle => rw [truly, direct_settle] at hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
      | enter a₀ =>
        rw [truly, direct_enter] at hr
        obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        simp only [onItems, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hd
        obtain ⟨m, hm, u', -, rfl⟩ := hd
        intro a
        by_cases e : a = a₀
        · simp only [Vault.keep, e, update_self]; exact Stock.key_short hm
        · simpa only [Vault.keep, update_of_ne e] using w a
set_option maxRecDepth 8000 in
theorem sent_step {x : Call p Γ} (h : ¬ Wire.Finishes x) (B : Book p Γ) : Leaves (fun o => o.2.sent = B.sent) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split <;> assumption
  cases x with
  | key => exact fun _ => rfl
  | propose | restart => exact rfl
  | drop => simp only [Book.step]; split <;> exact rfl
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | finish => exact (h trivial).elim
      | close => exact rfl
      | join | fail | pass | spoil | round => exact ite rfl rfl
      | nonce | block | enter | showNonce | showBlock | showAttempt => exact ite (fun o => by cases o <;> exact rfl) rfl
      | hear => simp only [Book.act]; split; exacts [fun _ _ _ _ => rfl, rfl]
      | tell => simp only [Book.act]; split; exacts [ite (by show Book.sent _ = _; split_ifs <;> rfl) rfl, rfl]
      | top => simp only [Book.act]; split; exacts [ite (fun o => by cases o <;> exact rfl) rfl, rfl]
      | openBlock | openNonce => simp only [Book.act]; split; exacts [ite (ite (fun o => by cases o <;> exact rfl) rfl) rfl, rfl]
    · exact rfl
theorem coupled_some {β γ : Type} {Rel : β → γ → Prop} {a : PMF β} {b : PMF γ} (h : Coupled Rel 1 0 a b) {x} (hx : x ∈ a.support) :
    ∃ y ∈ b.support, Rel x y := by
  by_contra z
  push Not at z
  have := h (fun y => ind (y = x)) (fun y => ind (Rel x y)) (fun _ => ind_le_one _) fun _ _ r => ind_mono fun e => e ▸ r
  rw [mean_congr b (g' := fun _ => 0) fun y hy => ind_neg (z y hy), mean_const, mul_zero, add_zero, mean_ind_eq] at this
  exact hx (le_antisymm this zero_le)

variable (C' key k) in
/-- The sums of the messages are the sums of the terms and of the pads that are open. -/
structure Adds (s : Base p Γ) (L : Links p R) (S : Sums p R) : Prop where
  pads : Open (crowd s.1) L ⟨L.who, fun l => S l + lift L.kept l - ∑ i ∈ L.who l, bare C' key k s l i, L.kept⟩
  kept : ∀ a v j, j ∉ L.who (.nonce a v) → L.kept a v j = 0
  noted : Noted s.1 (⟨L.who, 0⟩ : Notes p R)
theorem Adds.keeps {S} (h : Adds C' key k s L S) (f : Fine Q g key s) (w : Keeps s s') : Adds C' key k s' L S := by
  refine ⟨?_, h.kept, fun l i hi => (h.noted l i hi).grows w.toGrows⟩
  have (l : Label p) : ∑ i ∈ L.who l, bare C' key k s' l i = ∑ i ∈ L.who l, bare C' key k s l i := sum_congr rfl fun i hi => bare_keeps f w (h.noted l i hi) i
  simp only [this]; exact h.pads.stays fun _ _ => crowd_stays w.requests
theorem Adds.post {S} (h : Adds C' key k s L S) (f : Fine Q g key s) {j} {l : Label p} (sent : Sent s.1 j l) (ρ) {m}
    (hm : m ∈ (postOn Links.send C' key k { reply := ρ } s L j l).support) :
    Adds C' key k s m.2 (added S m.1) ∧ j ∈ m.2.who l ∧ ∀ l', L.who l' ⊆ m.2.who l' := by
  obtain ⟨m', hm', e, o⟩ := coupled_some (h.pads.post (C' := C') (key := key) (k := k) { reply := ρ } j l) hm
  obtain ⟨r, hr, hj⟩ := sent.crew f
  have own : term C' r.crew j { reply := ρ } (values key k 0 s l.attempt) l = bare C' key k s l j := by
    rw [bare, show s.1.requests[_]? = _ from hr]; cases l <;> rfl
  simp only [postOn, show s.1.requests[_]? = _ from hr, Option.elim, Gaps.send, own] at hm'
  obtain ⟨msg, who, pads, kept⟩ := m
  split_ifs at hm' with new last
  rotate_left 2
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hm'
    obtain ⟨rfl, rfl, -⟩ := id o; obtain rfl : msg = none := e
    exact ⟨⟨o, h.kept, h.noted⟩, by simpa [hj] using new, fun _ => le_rfl⟩
  all_goals
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm'
    obtain ⟨rfl, rfl, -⟩ := id o; obtain rfl : msg = _ := e
    have hj' := (mem_sdiff.1 new).2
    refine ⟨⟨?_, fun a v i hi => ?_, fun l' i hi => ?_⟩, by simp, fun l' => ?_⟩
    · convert o using 2
      funext l'
      by_cases z : l' = l
      · subst z
        simp only [added, update_self, sum_insert hj']
        rw [add_assoc, shown_lift fun a v e => h.kept a v j (e ▸ hj')]; abel
      · simp only [added, update_of_ne z, lift_keep z]
    · cases l with
      | nonce a' v' =>
        by_cases z : (a, v) = (a', v')
        · cases z
          simp only [update_self, mem_insert, not_or] at hi
          simp only [Label.keep, update_self, update_of_ne hi.1]; exact h.kept _ _ _ hi.2
        · have ne : Label.nonce (p := p) a v ≠ .nonce a' v' := by rintro ⟨⟩; exact z rfl
          simp only [update_of_ne ne] at hi
          exact (congrArg (·.2 i) (lift_keep (R := R) ne)).trans (h.kept a v i hi)
      | _ => simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] at hi; exact h.kept a v i hi
    · by_cases z : l' = l
      · subst z; simp only [update_self, mem_insert] at hi; exact hi.elim (· ▸ sent) (h.noted _ _)
      · simp only [update_of_ne z] at hi; exact h.noted _ _ hi
    · by_cases z : l' = l
      · subst z; simp only [update_self]; exact subset_insert _ _
      · simp only [update_of_ne z]; exact le_rfl
theorem Adds.total {S} (G : Given R C' ε) (h : Adds C' key k s L S) {l : Label p} {r} (hr : s.1.At l.attempt.1 r) (all : Γ.honest r.crew ⊆ L.who l) :
    S l + lift L.kept l = total r.crew key.2 k (topBits s l.attempt) (s.2.2.draw s.2.1 l.attempt) l := by
  obtain ⟨sub, eq⟩ := h.pads.2.2 l
  rw [crowd_at hr] at sub eq
  simp only [sdiff_eq_empty_iff_subset.2 all, sum_empty, sum_const_zero, sub_eq_zero] at eq
  rw [eq, Subset.antisymm sub all, ← sum_terms G.ok G.rings G.sub G.card]
  exact sum_congr rfl fun i _ => by rw [bare, show s.1.requests[_]? = _ from hr]; rfl

variable (C' Q g key k) in
structure Along (s : Base p Γ) (u : (Book p Γ × Sums p R) × Base p Γ × Links p R) : Prop where
  (same : u.2.1 = s) (book : u.1.1 = s.1) (fine : Fine Q g key s) (adds : Adds C' key k s u.2.2 u.1.2) (back : Back s.1 (⟨u.2.2.who, 0⟩ : Notes p R))
  short : ∀ a, Short (s.2.2.masks a)
  sent : ∀ a i, i ∈ s.1.sent a → ∃ v, s.1.opens a p.slots i = some v ∧ i ∈ u.2.2.who (.release a v (truths key s a v.chal).2.2)
variable (Q g key) in
def plainly : (x : Bytes ⊕ Call p Γ) → Base p Γ → PMF (Two (fun _ => Out) Call.Reply x × Base p Γ)
  | .inl x, s => .pure (g x, s)
  | .inr x, s => base Q g key x s

set_option maxRecDepth 8000 in
theorem along (G : Given R C' ε) (big : 72 ≤ R.modulus) (x) (s : Base p Γ) (u) (h : Along C' Q g key k s u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Along C' Q g key k r.2 r'.2) 1 0 (plainly Q g key x s) (under (wire C' Q g key k) passes x u) := by
  obtain ⟨⟨B, S⟩, s', L⟩ := u
  obtain ⟨e₁, e₂, f, ad, b, sh, st⟩ := h
  obtain rfl : s = s' := e₁.symm
  obtain rfl : B = s.1 := e₂
  have h : Along C' Q g key k s ((s.1, S), s, L) := ⟨rfl, rfl, f, ad, b, sh, st⟩
  have moved {s' : Base p Γ} {L' : Links p R} (w : Keeps s s') (le : ∀ l, L.who l ⊆ Links.who L' l) (a i) (hi : i ∈ s.1.sent a) :
      ∃ v, s'.1.opens a p.slots i = some v ∧ i ∈ L'.who (.release a v (truths key s' a v.chal).2.2) := by
    obtain ⟨v, x, y⟩ := st a i hi
    refine ⟨v, w.opens _ _ _ _ x, le _ ?_⟩
    rwa [truths, (w.draw a (f.rounded a i ((f.inv.sound.opens _ _ _ _ x).1.1.trans_ne nofun))).1]
  rcases x with x | x
  · simp only [under, passes, lawWith_map, lawWith_call]
    rw [show wire C' Q g key k (.inl x) (s, L) = .pure (g x, s, L) from rfl, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, h⟩
  intro F F' _ le
  rw [one_mul, add_zero]
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  · simp only [under, passes, pass, plainly]
    have refused (no : ∀ v r, waits s.1 (n, i) j = some v → s.1.At n r →
        ¬ ((∀ l ∈ Γ.honest r.crew, s.1.opens (n, i) p.slots l = some v) ∧ (v.top, v.low, ψ) = s.1.truth (n, i))) :
        mean (base Q g key (.act n (.finish i j ψ)) s) F ≤ F' (none, (s.1, S), s, L) := by
      have : Book.step Q (.act n (.finish i j ψ)) s.1 = pure (none, s.1) := by
        simp only [Book.step]; split
        next r _ hr =>
          simp only [Book.act]; split
          next st v e => refine if_neg fun c => ?_; obtain ⟨rfl, c⟩ := c; exact no v r (by simp [waits, e]) hr c
          next => rfl
        next => rfl
      rw [base, whole, this]; exact (mean_pure _ _).trans_le (le _ _ ⟨rfl, h⟩)
    split
    next v r w hr =>
      split_ifs with c
      swap; · exact (refused fun v' r' w' hr' => by cases w.symm.trans w'; cases hr.symm.trans hr'; exact c).trans_eq (by simp [lawWith_pure])
      have hp := waits_some w
      have hj : j ∈ Γ.honest r.crew := f.inv.sound.honest hr (by rw [(f.inv.sound.phase _ _ _ _ hp).1]; nofun)
      have tr : told s.1 (n, i) _ _ _ = truths key s (n, i) v.chal := f.all_true (a := (n, i)) hr G.ok c.1
      rw [← c.2] at tr
      have check : (S (.nonce (n, i) v)).2 j + L.kept (n, i) v j = R.tag (k j) (told s.1 (n, i) v.top v.low ψ) :=
        (congrArg (·.2 j) (ad.total (l := .nonce (n, i) v) G hr fun l hl => (b _ _ _ (c.1 l hl)).1)).trans
          ((if_pos (mem_sdiff.1 hj).1).trans (congrArg _ tr.symm))
      obtain ⟨z, hz, hz', fin⟩ := base_finish f ψ hp hr c.1 (b _ _ _ (c.1 j hj)).2
      simp only [fin, if_pos c.2, mean_pure, lawWith_map, ask, lawWith_call, wire, shown, moveOn, finishOn, w, if_pos check, mean_map]
      split_ifs with test
      · have kp := keeps_ended s (n, i) j
        rw [mean_map]
        refine le_mean _ fun m hm => le _ _ ?_
        obtain ⟨a1, a2, a3⟩ := (ad.keeps f kp).post (f.ended j (n, i)) (l := .release (n, i) v ψ) ⟨by simp [ended], _, (f.inv.sound.opens _ _ _ _ (c.1 j hj)).1.1⟩ _ hm
        have now (a l) (hl : l ∈ (ended s.1 (n, i) j).sent a) : ∃ w, s.1.opens a p.slots l = some w ∧
            l ∈ m.2.who (.release a w (truths key s a w.chal).2.2) := by
          by_cases e : a = (n, i) ∧ l = j
          · obtain ⟨rfl, rfl⟩ := e; exact ⟨v, c.1 _ hj, by rw [← tr]; exact a2⟩
          · refine moved kp a3 a l ?_
            by_cases e' : a = (n, i)
            · subst e'; simpa [ended, show l ≠ j from fun z => e ⟨rfl, z⟩] using hl
            · simpa only [ended, update_of_ne e'] using hl
        refine ⟨congrArg some ?_, rfl, rfl, f.ended j (n, i), a1, fun a l w e => ⟨a3 _ (b a l w e).1, (b a l w e).2⟩, sh, now⟩
        simp only [test, true_and]
        split_ifs with all
        · have := a1.total (l := .release (n, i) v ψ) G hr fun l hl => by
            obtain ⟨w, x, y⟩ := now _ l (all l hl)
            cases x.symm.trans (c.1 l hl); rwa [← tr] at y
          rw [hz all, (add_zero _).symm.trans this]; exact congrArg some (read_cast big (sh _)).symm
        · exact hz' all
      · rw [mean_pure]
        have kp := keeps_close s (n, i) j
        exact le _ _ ⟨by simp [test], rfl, rfl, f.close j (n, i), ad.keeps f kp, b, sh, st⟩
    next no => exact (refused fun v r w hr => (no v r w hr).elim).trans_eq (by simp [lawWith_pure])
  · have : pass x (s.1, S) = (fun o => (o.1.1, o.2, added S o.1.2)) <$> ask (R := R) x := by
      cases x with
      | act n y => cases y <;> first | rfl | exact (no trivial).elim
      | _ => rfl
    simp only [under, passes, plainly, this, lawWith_map, ask, lawWith_call, wire, shown, moveOn_other no, otherOn, mean_map, mean_bind]
    refine mean_mono _ fun o ho => le_mean _ fun m hm => le _ _ ⟨rfl, ?_⟩
    obtain ⟨f', w⟩ := f.step G.ok ho
    obtain ⟨s1, s2⟩ := leaves_fixed (leaves_serve (sends_step (Q := Q) no s.1) _ _) _ _ (mem_base ho)
    have sh' := (runs_short (f.inv.step G.ok x) sh).same.2 _ (mem_base ho)
    have sent := leaves_fixed (leaves_serve (sent_step (Q := Q) no s.1) _ _) _ _ (mem_base ho)
    rcases z : sends o.2.1 x o.1 with _ | ⟨j, l⟩ <;> rw [z] at hm
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hm
      exact ⟨rfl, rfl, f', ad.keeps f w, fun a i v e => ⟨(s2 a i v e).elim (fun e => (b a i v e).1) fun e => by simp [z] at e, base_key ho e b⟩,
        sh', fun a i hi => moved w (fun _ => le_rfl) a i (sent ▸ hi)⟩
    · obtain ⟨a1, a2, a3⟩ := (ad.keeps f w).post f' (s1 j l z).1 0 hm
      refine ⟨rfl, rfl, f', a1, fun a i v e => ⟨(s2 a i v e).elim (fun e => a3 _ (b a i v e).1) fun e => ?_, base_key ho e b⟩,
        sh', fun a i hi => moved w a3 a i (sent ▸ hi)⟩
      rw [z] at e; cases e; exact a2
theorem follow_run (G : Given R C' ε) (big : 72 ≤ R.modulus) (A : Network p Γ α) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = r'.2.1) 1 0 (fixed (V := fun _ => Out) g ((fun r => (r.1.1, r.1.2, r.2)) <$> (around Q A).serve (keeper key) ({}, {})))
      (lawWith (wire C' Q g key k) (follow R A) (({}, {}, {}), {})) := fun F F' one le => by
  have start : Along (p := p) C' Q g key k ({}, {}, {}) (({}, 0), ({}, {}, {}), {}) := ⟨rfl, rfl, .start,
    ⟨⟨rfl, rfl, fun l => ⟨empty_subset _, by cases l <;> simp [lift]⟩⟩, fun _ _ _ _ => rfl, nofun⟩, nofun,
    fun _ => ⟨by simp [size], by simp [size]⟩, nofun⟩
  have := mean_le_until (Doom := fun _ => False) (F := F) (F' := fun r => F' (r.1, r.2.2)) (fun _ _ d => d.elim)
    (fun x s u h _ => (along G big x s u h).mono (fun _ _ => .inr) le_rfl le_rfl) one (fun _ _ d => d.elim)
    (fun a s u h => le _ _ ⟨rfl, h.same.symm⟩) A start
  rw [one_mul, add_zero, follow, lawWith_map, mean_map, mean_lawWith_serve]
  refine Eq.trans_le ?_ this
  rw [fixed_fmap, mean_map, fixed_serve, NunatakCores.Witness.around_eq, mean_lawWith_serve]
  congr 2
  funext x s
  rw [under, ← fixed_serve]
  rcases x with x | x
  exacts [PMF.pure_map .., (fixed_fmap g _ _).symm]

/-- **The game on messages gives the adversary all that the ideal steps give.** -/
theorem follows (G : Given R C' ε) (big : 72 ≤ R.modulus) (A : Network p Γ (Bytes × Sig)) :
    Pr (signing Q A) ≤ Pr (Wire.game C' Q (follow R A)) := pr_le _ _ fun g => by
  simp only [signing, Wire.game, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun key _ => le_mean _ fun k _ => ?_
  let φ (a : Bytes × Sig) (l : List Bytes) := mean (fixed (V := fun _ => Out) g (accepts call 55 key.pub.pk a.1 a.2)) fun b => ind (b ∧ a.1 ∉ l)
  have := follow_run (Q := Q) (g := g) (key := key) (k := keys ({} : Named R).bad k) G big A (fun r => φ r.1 r.2.1.signed) (fun r => φ r.1 r.2.1.1.signed)
    (fun _ => mean_ind_le_one _ _) fun _ _ e => by rw [e.1, e.2]
  rw [one_mul, add_zero, fixed_fmap, mean_map] at this
  refine Eq.trans_le ?_ (this.trans_eq ?_)
  · simp only [fixed_ret, mean_pure]; rfl
  · have keeps : MoulinCores.Costs (changes ({} : Named R).bad) (follow R A) 0 := by
      have no (x : Call p Γ) (ρ) : changes ({} : Named R).bad (.inr (x, { reply := ρ })) ≤ 0 := (if_pos fun _ => by cases x <;> simp [named]).le
      refine (MoulinCores.Costs.serve (c := fun _ => 0) ?_ (.zero _ _) _).map
      rintro (x | x) ⟨B, S⟩
      · exact .map (.call (if_pos fun _ => rfl).le)
      rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
      · simp only [passes, pass]; split
        exacts [.ite (.map (.call (no ..))) trivial, trivial]
      · cases x with
        | act n y => cases y <;> first | exact (h trivial).elim | exact .map (.call (no _ 0))
        | _ => exact .map (.call (no _ 0))
    have := congrArg (mean · fun r => φ r.1 r.2.1.1.1.signed) (wired_keeps (C' := C') (Q := Q) (g := g) (key := key) (k := k) keeps (({}, {}, {}), {}))
    rw [mean_map] at this
    rw [fixed_serve]
    simp only [fixed_ret, mean_pure]
    refine this.symm.trans ?_
    congr 2
    funext x s
    exact (fixed_host k x s).symm

open NunatakCores.Witness in
/-- **A run on messages reaches a signature.** Three of five sign and two holders are corrupt. Under each hash, short key, tag keys and message, some run
passes Check at both honest signers, signs the message, and the release that the messages add up to gives a triple that the stock verifier accepts. -/
theorem plays {R : Rings five} {C' : Finset five.Party} (G : Given R C' ε) (big : 72 ≤ R.modulus) (hQ : 0 < Q) (hs : Short key.2) (k : five.Party → R.Keys)
    (msg : Bytes) : ∃ r ∈ (lawWith (wire C' Q g key k) (follow R (do
      let r ← batch (∑ j, zeros.bits j) (zeros.R key.1.2) (honestRound zeros 0); pure (r.1, ← message msg))) (({}, {}, {}), {})).support,
    r.2.1.1.signed = [msg] ∧ ∃ rel, r.1.2.2.2 = some rel ∧ accepted g key.pub.pk (msg, formed key.pub.pk
      (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.2.1))) (chalOf g key.pub.pk msg r.1.2.1) r.1.2.1 r.1.2.2.1 r.1.1 rel) = 1 := by
  obtain ⟨r, hr, h⟩ := NunatakCores.Witness.plays (Q := Q) (g := g) hQ hs msg
  obtain ⟨r', hr', e₁, e₂⟩ := coupled_some (follow_run (Q := Q) (g := g) (key := key) (k := k) G big _) (x := (r.1.1, r.1.2, r.2))
    (by rw [fixed_fmap, around_eq]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
  exact ⟨r', hr', by rw [← e₁, ← e₂]; exact h⟩
open NunatakCores.Witness in
/-- The premises of `plays` can be met. -/
theorem five_rings : ∃ R : Rings five, Given R five.C (1 / 2 ^ 252) ∧ 72 * 3 ≤ R.modulus := by
  obtain ⟨s, -⟩ := SeedEngine.Witness.exists_spots (H := five.Party) (GaloisField 2 8) (by rw [GaloisField.card 2 8 (by norm_num)]; simp) (0 : Fin (0 + 1))
  obtain ⟨ι⟩ := SeedEngine.Witness.exists_embedding 2 8 256 (by norm_num)
  exact ⟨rings (by norm_num) s ι 0, ⟨five_ok, rings_ok .., le_rfl, by decide⟩, show 72 * 3 ≤ 2 ^ Nat.clog 2 (72 * 3) by decide⟩

/-! ## Controls -/
/-- Control: the points of `f + 1` holders give the value. -/
theorem one_more {H Λ : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) {a : Λ} (h : π.Slot a) (B O : Finset H) (hO : #O = #B + 1) (v : Λ) (y : H → Λ) :
    ∑ j ∈ O, π.weight a O j * π.fill a B v y j = v :=
  (SeedEngine.Points.shares_fill h Set.univ B v y).interpolate (Set.subset_univ _) (by omega)
/-- Control: with no pads, the terms of two signers that were told two challenges give `8 (c - c') s₁` times public factors. -/
theorem two_views (c : Γ.Crew) (i j : Γ.Party) (s : Pair) (W : Bits) (x : Draw p) (a : Name) (v v' : Told) :
    let f (l : Γ.Party) := R.res.weight R.atRes (Γ.signers c) l * R.res.phi R.atRes C' (R.res.x l)
    f j • (term C' c i {} (shared s k 0 W x) (.nonce (p := p) a v)).1 - f i • (term C' c j {} (shared s k 0 W x) (.nonce (p := p) a v')).1 =
      (f i * f j * 8) • (scale v.chal (modq s.1) - scale v'.chal (modq s.1)) := by
  funext e
  simp only [term, shared, Pi.zero_apply, fill_zero, scale_mul, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring
end NunatakCores.Wire.Witness
