import NunatakCores.Plain.Wire.Proof.Top
import NunatakCores.Plain.Witness.Run
import NunatakCores.Wire.Witness.Follow
/-! # The exact form: a caller that adds the messages up, and a run that signs -/
noncomputable section
namespace NunatakCores.Plain.Wire.Witness
open Classical Finset Function Common Common.KeyOnly
open NunatakCores.Wire (Rings Tag Label Links Message Notes Gaps Open lift Given total shown_lift lift_keep)
open NunatakCores.Wire.Witness (Sums added coupled_some rings rings_ok)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} (wd : Widths) {down : Fq →+ ZMod R.modulus} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key}
variable {ε : ℝ} {α : Type} {k : Γ.Party → R.Keys} {s s' : Base p Γ} {L : Links p R}

def read (y : Vec 5 (ZMod R.modulus)) : Vec 5 ℤ := fun i => (y i).val
/-- All points that are named are zero. At the last act of a signer on true values the reply is the sum of the tags toward it, and after the
last release the sum of the releases shows. -/
def pass (pub : Public) : (x : Call p Γ) → Book p Γ × Sums p R → Prog (Move p R) Move.Shows (x.Reply × Book p Γ × Sums p R)
  | .act n (.finish i j ψ), (B, S) => match waits B (n, i) j, B.requests[n]? with
    | some v, some r => if (∀ l ∈ Γ.honest r.crew, B.opens (n, i) p.slots l = some v) ∧ (v.top, v.low, ψ) = B.truth (n, i) then
        (fun o => let S := added S o.1.2
          (o.1.1.map fun _ => if Passes wd pub.2 B (n, i) v ψ ∧ ∀ l ∈ Γ.honest r.crew, l ∈ o.2.sent (n, i) then some (read (S (.release (n, i) v ψ))) else none, o.2, S)) <$>
          call (R := Move.Shows) (.act n (.finish i j ψ), { reply := (S (.nonce (n, i) v)).2 j })
      else pure (none, B, S)
    | _, _ => pure (none, B, S)
  | x, (_, S) => (fun o => (o.1.1, o.2, added S o.1.2)) <$> call (R := Move.Shows) (x, {})
variable (R) in
/-- A caller of the signers as a player on messages. -/
def follow (pub : Public) (A : Prog (Call p Γ) Call.Reply α) : Prog (Move p R) Move.Shows α := Prod.fst <$> A.serve (pass wd pub) ({}, 0)
variable {wd}

/-- A release in range. -/
def Small (wd : Widths) (m : Pair) : Prop := ∀ i, 0 ≤ m.1 i ∧ m.1 i < wd.W * wd.I
theorem read_cast (h : 8 * (wd.W * wd.I) ≤ R.modulus) {x : Draw p} (hx : Small wd x.masks) :
    read (R := R) (fun i => (x.release i : ZMod R.modulus)) = x.release := by
  funext i
  have a := hx i
  have b := ZMod.val_lt (x.items.1.u i)
  have h' : 8 * ((wd.W : ℤ) * wd.I) ≤ R.modulus := by exact_mod_cast h
  have e : (x.release i : ZMod R.modulus) = ((x.release i).toNat : ℕ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by simp only [Draw.release]; omega)]
  simp only [read, e]
  rw [ZMod.val_natCast_of_lt (by simp only [Draw.release]; omega), Int.toNat_of_nonneg (by simp only [Draw.release]; omega)]
theorem runs_small (pos : 0 < wd.W * wd.I) {Φ : α → Seen p → Vault p → Prop} {c : Asker p α} {s V} (h : Runs wd Q g key Φ c s V) (cp : ∀ a, V.copies a = none)
    (wf : s.Wf wd Q) (w : ∀ a, Small wd (V.masks a)) : Runs wd Q g key (fun _ _ V' => ∀ a, Small wd (V'.masks a)) c s V := by
  induction c generalizing s V with
  | ret a => exact w
  | draw q f ih => exact fun b => ih b (h b) cp wf w
  | ask x f ih =>
    refine ⟨h.1, fun r hr => ih _ (h.2 r hr) ((draw_stays wf cp h.1.1 hr).1 ▸ cp) (wf.note h.1.1 _) ?_⟩
    cases x with
    | showNonce | showBlock | spoil | release | settle => rwa [(PMF.mem_support_pure_iff _ _).1 hr]
    | low | resp | nonce | early | block => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact w
    | arc => rw [truly, direct_arc, if_pos (cp _)] at hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
    | enter a₀ =>
      obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simp only [onItems, Widths.masks, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hd
      obtain ⟨_, ⟨m, hm, m', -, rfl⟩, u', -, rfl⟩ := hd
      intro a i
      by_cases e : a = a₀
      · simp only [Vault.keep, e, update_self]
        have := boxInt_range hm i
        have : (0 : ℤ) < wd.W * wd.I := by exact_mod_cast pos
        omega
      · simpa only [Vault.keep, update_of_ne e] using w a i
set_option maxRecDepth 8000 in
theorem sent_step {x : Call p Γ} (h : ¬ Finishes x) (B : Book p Γ) : Leaves (fun o => o.2.sent = B.sent) (Book.step wd g Q key.pub x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Asker p β} {P} (x : Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split <;> assumption
  cases x with
  | propose | restart => exact rfl
  | drop => simp only [Book.step]; split <;> exact rfl
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | finish => exact (h trivial).elim
      | close => exact rfl
      | join | fail | pass | spoil => exact ite rfl rfl
      | round => simp only [Book.act]; split; exacts [ite rfl rfl, rfl]
      | nonce | early | arc | block | enter | showNonce | showBlock | showAttempt => exact ite (fun o => by cases o <;> exact rfl) rfl
      | hear => simp only [Book.act]; split; exacts [rfl, rfl]
      | tell => simp only [Book.act]; split; exacts [ite rfl rfl, rfl]
      | top => simp only [Book.act]; split; exacts [ite (fun o => by cases o <;> exact rfl) rfl, rfl]
      | openBlock | openNonce => simp only [Book.act]; split; exacts [ite (ite (fun o => by cases o <;> exact rfl) rfl) rfl, rfl]
    · exact rfl
variable (wd down C' key k) in
/-- The sums of the messages are the sums of the terms and of the pads that are open. -/
structure Adds (s : Base p Γ) (L : Links p R) (S : Sums p R) : Prop where
  pads : Open (crowd s.1) L ⟨L.who, fun l => S l + lift L.kept l - ∑ i ∈ L.who l, bare wd down C' key k s l i, L.kept⟩
  kept : ∀ a v j, j ∉ L.who (.nonce a v) → L.kept a v j = 0
  noted : Noted s.1 (⟨L.who, 0⟩ : Notes p R)
theorem Adds.keeps {S} (h : Adds wd down C' key k s L S) (f : Fine wd Q g key s) (w : Keeps wd key s s') : Adds wd down C' key k s' L S := by
  refine ⟨?_, h.kept, fun l i hi => (h.noted l i hi).grows w.toGrows⟩
  have (l : Label p) : ∑ i ∈ L.who l, bare wd down C' key k s' l i = ∑ i ∈ L.who l, bare wd down C' key k s l i := sum_congr rfl fun i hi => bare_keeps f w (h.noted l i hi) i
  simp only [this]; exact h.pads.stays fun _ _ => crowd_stays w.requests
theorem Adds.post {S} (h : Adds wd down C' key k s L S) (f : Fine wd Q g key s) {j} {l : Label p} (sent : Sent s.1 j l) (ρ) {m}
    (hm : m ∈ (postOn Links.send wd down C' key k { reply := ρ } s L j l).support) :
    Adds wd down C' key k s m.2 (added S m.1) ∧ j ∈ m.2.who l ∧ ∀ l', L.who l' ⊆ m.2.who l' := by
  obtain ⟨m', hm', e, o⟩ := coupled_some (open_post (wd := wd) (down := down) (C' := C') (key := key) (k := k) h.pads { reply := ρ } j l) hm
  obtain ⟨r, hr, hj⟩ := sent.crew f
  have own : term down C' r.crew j { reply := ρ } (values wd key k 0 s l.attempt) l = bare wd down C' key k s l j := by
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
theorem Adds.total {S} (G : Given R C' ε) (hd : Down wd down) (h : Adds wd down C' key k s L S) {l : Label p} {r} (hr : s.1.At l.attempt.1 r) (all : Γ.honest r.crew ⊆ L.who l) :
    S l + lift L.kept l = total r.crew key.2 k (topBits wd key s l.attempt) (s.2.1.draw s.2.2 l.attempt) l := by
  obtain ⟨sub, eq⟩ := h.pads.2.2 l
  rw [crowd_at hr] at sub eq
  simp only [sdiff_eq_empty_iff_subset.2 all, sum_empty, sum_const_zero, sub_eq_zero] at eq
  rw [eq, Subset.antisymm sub all, ← sum_terms G hd]
  exact sum_congr rfl fun i _ => by rw [bare, show s.1.requests[_]? = _ from hr]; rfl

variable (wd down C' Q g key k) in
structure Along (s : Base p Γ) (u : (Book p Γ × Sums p R) × Base p Γ × Links p R) : Prop where
  (same : u.2.1 = s) (book : u.1.1 = s.1) (fine : Fine wd Q g key s) (adds : Adds wd down C' key k s u.2.2 u.1.2) (back : Back s.1 (⟨u.2.2.who, 0⟩ : Notes p R))
  short : ∀ a, Small wd (s.2.2.masks a)
  sent : ∀ a i, i ∈ s.1.sent a → ∃ v, s.1.opens a p.slots i = some v ∧ i ∈ u.2.2.who (.release a v (truths wd key s a v.chal).2.2)
set_option maxRecDepth 8000 in
theorem along (G : Given R C' ε) (hd : Down wd down) (pos : 0 < wd.W * wd.I) (big : 8 * (wd.W * wd.I) ≤ R.modulus) (x) (s : Base p Γ) (u) (h : Along wd down C' Q g key k s u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Along wd down C' Q g key k r.2 r'.2) 1 0 (base wd Q g key x s) (under (host wd down C' Q g (key, k)) (pass wd key.pub) x u) := by
  obtain ⟨⟨B, S⟩, s', L⟩ := u
  obtain ⟨e₁, e₂, f, ad, b, sh, st⟩ := h
  obtain rfl : s = s' := e₁.symm
  obtain rfl : B = s.1 := e₂
  have h : Along wd down C' Q g key k s ((s.1, S), s, L) := ⟨rfl, rfl, f, ad, b, sh, st⟩
  have moved {s' : Base p Γ} {L' : Links p R} (w : Keeps wd key s s') (le : ∀ l, L.who l ⊆ Links.who L' l) (a i) (hi : i ∈ s.1.sent a) :
      ∃ v, s'.1.opens a p.slots i = some v ∧ i ∈ L'.who (.release a v (truths wd key s' a v.chal).2.2) := by
    obtain ⟨v, x, y⟩ := st a i hi
    refine ⟨v, w.opens _ _ _ _ x, le _ ?_⟩
    have := w.draw a (f.rounded a i ((f.inv.sound.opens _ _ _ _ x).1.1.trans_ne nofun))
    rwa [truths, this.1, this.2]
  intro F F' _ le
  rw [one_mul, add_zero]
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | no
  · simp only [under, pass]
    have refused (no : ∀ v r, waits s.1 (n, i) j = some v → s.1.At n r →
        ¬ ((∀ l ∈ Γ.honest r.crew, s.1.opens (n, i) p.slots l = some v) ∧ (v.top, v.low, ψ) = s.1.truth (n, i))) :
        mean (base wd Q g key (.act n (.finish i j ψ)) s) F ≤ F' (none, (s.1, S), s, L) := by
      have : Book.step wd g Q key.pub (.act n (.finish i j ψ)) s.1 = pure (none, s.1) := by
        simp only [Book.step]; split
        next r hr =>
          simp only [Book.act]; split
          next st v _ e _ => refine if_neg fun c => ?_; obtain ⟨rfl, c⟩ := c; exact no v r (by simp [waits, e]) hr c
          next => rfl
        next => rfl
      rw [base, wholeLaw, this, mean_map]; exact (mean_pure _ _).trans_le (le _ _ ⟨rfl, h⟩)
    split
    next v r w hr =>
      split_ifs with c
      swap; · exact (refused fun v' r' w' hr' => by cases w.symm.trans w'; cases hr.symm.trans hr'; exact c).trans_eq (by simp [lawWith_pure])
      have hp := waits_some w
      have hj : j ∈ Γ.honest r.crew := f.inv.sound.honest hr (by rw [(f.inv.sound.phase _ _ _ _ hp).1]; nofun)
      have tr : told s.1 (n, i) _ _ _ = truths wd key s (n, i) v.chal := f.all_true (a := (n, i)) hr G.ok c.1
      rw [← c.2] at tr
      have check : (S (.nonce (n, i) v)).2 j + L.kept (n, i) v j = R.tag (k j) (told s.1 (n, i) v.top v.low ψ) :=
        (congrArg (·.2 j) (ad.total (l := .nonce (n, i) v) G hd hr fun l hl => b _ _ _ (c.1 l hl))).trans
          ((if_pos (mem_sdiff.1 hj).1).trans (congrArg _ tr.symm))
      obtain ⟨z, hz, hz', fin⟩ := base_finish f ψ hp hr c.1
      simp only [fin, if_pos c.2, mean_pure, lawWith_map, lawWith_call, host, shown, moveOn, finishOn, w, if_pos check, mean_map]
      split_ifs with test
      · have kp := keeps_ended (wd := wd) (key := key) s (n, i) j
        rw [mean_map]
        refine le_mean _ fun m hm => le _ _ ?_
        obtain ⟨a1, a2, a3⟩ := (ad.keeps f kp).post (f.ended j (n, i)) (l := .release (n, i) v ψ) ⟨by simp [ended], _, (f.inv.sound.opens _ _ _ _ (c.1 j hj)).1.1⟩ _ hm
        have now (a l) (hl : l ∈ (ended s.1 (n, i) j).sent a) : ∃ w, s.1.opens a p.slots l = some w ∧
            l ∈ m.2.who (.release a w (truths wd key s a w.chal).2.2) := by
          by_cases e : a = (n, i) ∧ l = j
          · obtain ⟨rfl, rfl⟩ := e; exact ⟨v, c.1 _ hj, by rw [← tr]; exact a2⟩
          · refine moved kp a3 a l ?_
            by_cases e' : a = (n, i)
            · subst e'; simpa [ended, show l ≠ j from fun z => e ⟨rfl, z⟩] using hl
            · simpa only [ended, update_of_ne e'] using hl
        refine ⟨congrArg some ?_, rfl, rfl, f.ended j (n, i), a1, fun a l w e => a3 _ (b a l w e), sh, now⟩
        simp only [test, true_and]
        split_ifs with all
        · have := a1.total (l := .release (n, i) v ψ) G hd hr fun l hl => by
            obtain ⟨w, x, y⟩ := now _ l (all l hl)
            cases x.symm.trans (c.1 l hl); rwa [← tr] at y
          rw [hz all, (add_zero _).symm.trans this]; exact congrArg some (read_cast big (sh _)).symm
        · exact hz' all
      · rw [mean_pure]
        have kp := keeps_close (wd := wd) (key := key) s (n, i) j
        exact le _ _ ⟨by simp [test], rfl, rfl, f.close j (n, i), ad.keeps f kp, b, sh, st⟩
    next no => exact (refused fun v r w hr => (no v r w hr).elim).trans_eq (by simp [lawWith_pure])
  · have : pass wd key.pub x (s.1, S) = (fun o => (o.1.1, o.2, added S o.1.2)) <$> call (R := Move.Shows) (x, ({} : Named R)) := by
      cases x with
      | act n y => cases y <;> first | rfl | exact (no trivial).elim
      | _ => rfl
    simp only [under, this, lawWith_map, lawWith_call, host, shown, moveOn_other no, otherOn, mean_map, mean_bind]
    refine mean_mono _ fun o ho => le_mean _ fun m hm => le _ _ ⟨rfl, ?_⟩
    obtain ⟨f', w⟩ := f.step G.ok ho
    obtain ⟨s1, s2⟩ := leaves_law (sends_step (wd := wd) (g := g) (Q := Q) (key := key) no s.1) _ _ _ (mem_base ho)
    have sh' := (runs_small pos (f.inv.step G.ok x) f.inv.exact.copies f.inv.wf sh).same.2 _ (mem_base ho)
    have sent := leaves_law (sent_step (wd := wd) (g := g) (Q := Q) (key := key) no s.1) _ _ _ (mem_base ho)
    rcases z : sends o.2.1 x o.1 with _ | ⟨j, l⟩ <;> rw [z] at hm
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hm
      exact ⟨rfl, rfl, f', ad.keeps f w, fun a i v e => (s2 a i v e).elim (b a i v) fun e => by simp [z] at e,
        sh', fun a i hi => moved w (fun _ => le_rfl) a i (sent ▸ hi)⟩
    · obtain ⟨a1, a2, a3⟩ := (ad.keeps f w).post f' (s1 j l z).1 0 hm
      refine ⟨rfl, rfl, f', a1, fun a i v e => (s2 a i v e).elim (fun e => a3 _ (b a i v e)) fun e => ?_,
        sh', fun a i hi => moved w a3 a i (sent ▸ hi)⟩
      rw [z] at e; cases e; exact a2
theorem follow_run (G : Given R C' ε) (hd : Down wd down) (pos : 0 < wd.W * wd.I) (big : 8 * (wd.W * wd.I) ≤ R.modulus) (A : Prog (Call p Γ) Call.Reply α) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = r'.2.1) 1 0 (lawWith (base wd Q g key) A ({}, {}, {}))
      (lawWith (host wd down C' Q g (key, k)) (follow R wd key.pub A) (({}, {}, {}), {})) := fun F F' one le => by
  have start : Along (p := p) wd down C' Q g key k ({}, {}, {}) (({}, 0), ({}, {}, {}), {}) := ⟨rfl, rfl, .start,
    ⟨⟨rfl, rfl, fun l => ⟨empty_subset _, by cases l <;> simp [lift]⟩⟩, fun _ _ _ _ => rfl, nofun⟩, nofun,
    fun _ _ => ⟨le_rfl, show (0 : ℤ) < wd.W * wd.I by exact_mod_cast pos⟩, nofun⟩
  rw [one_mul, add_zero, follow, lawWith_map, mean_map, mean_lawWith_serve]
  exact mean_le_until (Doom := fun _ => False) (F := F) (F' := fun r => F' (r.1, r.2.2)) (fun _ _ d => d.elim)
    (fun x s u h _ => (along G hd pos big x s u h).mono (fun _ _ => .inr) le_rfl le_rfl) one (fun _ _ d => d.elim)
    (fun a s u h => le _ _ ⟨rfl, h.same.symm⟩) A start

open Plain.Witness in
/-- **A run on messages reaches a signature.** Nine of 25 sign and two signers are honest, with a joint mask and the last step modulo `q`. -/
theorem plays (hQ : 0 < Q) (hs : Short key.2) (msg : Bytes) : ∃ (R : Rings crew) (down : Fq →+ ZMod R.modulus) (C' : Finset crew.Party),
    Given R C' (1 / 2 ^ 252) ∧ Down nine down ∧ nine.I ≠ 1 ∧ ∀ k, ∃ r ∈ (lawWith (host nine down C' Q g (key, k))
      (follow R nine key.pub (do batch 0 middle.known; message msg)) (({}, {}, {}), {})).support,
    r.2.1.1.signed = [msg] ∧ ∃ rel, r.1.2.2 = some rel ∧ accepted g key.pub.pk (msg, middle.signature nine key.1.2 key.pub.2
      (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.1))) (chalOf g key.pub.pk msg r.1.1) (r.1.1, 0, r.1.2.1) rel) = 1 := by
  obtain ⟨s, -⟩ := SeedEngine.Witness.exists_spots (H := crew.Party) (GaloisField 2 8) (by rw [GaloisField.card 2 8 (by norm_num)]; simp) (0 : Fin (0 + 1))
  obtain ⟨ι⟩ := SeedEngine.Witness.exists_embedding 2 8 256 (by norm_num)
  have ok := rings_ok (Γ := crew) (by norm_num) s ι 0
  have G : Given { rings (Γ := crew) (by norm_num) s ι 0 with modulus := q, pos := inferInstance } (insert 9 crew.C) (1 / 2 ^ 252) :=
    ⟨crew_ok, ⟨ok.slots, ok.back, ok.large, ok.apart⟩, subset_insert _ _, by decide⟩
  refine ⟨_, .id _, _, G, .inr fun _ => rfl, by decide, fun k => ?_⟩
  obtain ⟨r, hr, h⟩ := Plain.Witness.plays (Q := Q) (g := g) hQ hs msg
  obtain ⟨r', hr', e₁, e₂⟩ := coupled_some (follow_run (wd := nine) (Q := Q) (g := g) (key := key) (k := k) (down := .id _) G (.inr fun _ => rfl) (by decide)
    (show 8 * (72 * 4) ≤ q by decide) (do batch 0 middle.known; message msg)) (x := (r.1.1, r.1.2, r.2)) (by
      rw [lawWith_serve] at hr
      obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact hr')
  exact ⟨r', hr', by rw [← e₁, ← e₂]; exact h⟩
end NunatakCores.Plain.Wire.Witness
