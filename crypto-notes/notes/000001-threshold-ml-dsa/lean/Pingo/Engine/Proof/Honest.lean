import Pingo.Engine.Statement.Honest
import Pingo.Engine.Proof.Struct
import Pingo.Engine.Proof.Sums
import Pingo.Engine.Proof.Check
import Pingo.Engine.Proof.Shows
import Pingo.Engine.Proof.IdealEager
/-! An honest run passes. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


theorem each_support {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} (f : Fin n → Prog Q R β)
    (I : σ → Prop) (A : Fin n → σ → Prop) (B : Fin n → β → σ → Prop)
    (step : ∀ j s, I s → A j s → ∀ r ∈ (lawWith h (f j) s).support,
      I r.2 ∧ B j r.1 r.2 ∧ ∀ j' ≠ j, (A j' s → A j' r.2) ∧ ∀ a, B j' a s → B j' a r.2)
    {s : σ} (hI : I s) (hA : ∀ j, A j s) : ∀ r ∈ (lawWith h (each n f) s).support, I r.2 ∧ ∀ j, B j (r.1 j) r.2 := by
  induction n generalizing I s with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hI, fun j => j.elim0⟩
  | succ n ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨i1, b1, k1⟩ := step 0 s hI (hA 0) a ha
    obtain ⟨⟨i2, b2⟩, k2⟩ := ih (fun j => f j.succ) (fun s => I s ∧ B 0 a.1 s) (fun j => A j.succ) (fun j => B j.succ)
      (fun j s hs h1 r hr => by
        obtain ⟨x, y, z⟩ := step j.succ s hs.1 h1 r hr
        exact ⟨⟨x, (z 0 (Fin.succ_ne_zero j).symm).2 _ hs.2⟩, y, fun j' ne => z j'.succ fun e => ne (Fin.succ_injective _ e)⟩)
      ⟨i1, b1⟩ (fun j => (k1 j.succ (Fin.succ_ne_zero j)).1 (hA _)) b hb
    exact ⟨i2, fun j => Fin.cases b2 k2 j⟩

variable (G) in
/-- The host of the real world. -/
def rh : (c : G.Call) → G.Real × Tb G → PMF (Call.Ans G c × G.Real × Tb G) := G.real.answer

/-- The real world after the streams are named. -/
abbrev st (hid k : G.Table) (runs : G.Runs) (T : Tb G) : (G.Real × Tb G) := (⟨hid, some k, runs⟩, T)

variable {p : G.Plan} {hid : G.Table} {T : Tb G} {runs : G.Runs}

theorem ask_support {β : Type} (z : β) (f : Fin G.T → Prog G.Call (Call.Ans G) β) (A : Fin G.T → (G.Nonce → G.Run) → Prop)
    (B : Fin G.T → β → (G.Nonce → G.Run) → Prop)
    (step : ∀ j, Honest p.L j → ∀ runs, A j (runs (p.L.S j)) → ∀ r ∈ (lawWith (rh G) (f j) (st hid p.known runs T)).support,
      ∃ ν x, r.2 = st hid p.known (runs.set (p.L.S j) ν x) T ∧ B j r.1 (runs.set (p.L.S j) ν x (p.L.S j)))
    (hA : ∀ j, Honest p.L j → A j (runs (p.L.S j))) :
    ∀ r ∈ (lawWith (rh G) (p.ask z f) (st hid p.known runs T)).support, ∃ runs', r.2 = st hid p.known runs' T ∧
      ∀ j, (Honest p.L j → B j (r.1 j) (runs' (p.L.S j))) ∧ (¬ Honest p.L j → r.1 j = z) := fun r hr => by
  obtain ⟨⟨runs', e⟩, k⟩ := each_support _ (fun s : (G.Real × Tb G) => ∃ runs, s = st hid p.known runs T)
    (fun j s => Honest p.L j → A j (s.1.runs (p.L.S j)))
    (fun j a s => (Honest p.L j → B j a (s.1.runs (p.L.S j))) ∧ (¬ Honest p.L j → a = z))
    (by
      rintro j _ ⟨runs, rfl⟩ h1 r hr
      by_cases hj : Honest p.L j
      · rw [if_pos hj] at hr
        obtain ⟨ν, x, e, b⟩ := step j hj runs (h1 hj) r hr
        have keep : ∀ j' ≠ j, r.2.1.runs (p.L.S j') = runs (p.L.S j') := fun j' ne => by
          rw [e]; funext ν'; exact set_ne _ _ fun k => ne (p.L.S.injective k.1)
        refine ⟨⟨_, e⟩, ⟨fun _ => by rw [e]; exact b, fun n => absurd hj n⟩, fun j' ne => ?_⟩
        rw [keep j' ne]
        exact ⟨id, fun _ => id⟩
      · rw [if_neg hj] at hr
        obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨⟨_, rfl⟩, ⟨fun k => absurd k hj, fun _ => rfl⟩, fun _ _ => ⟨id, fun _ => id⟩⟩)
    ⟨runs, rfl⟩ hA r hr
  exact ⟨runs', e, by rwa [e] at k⟩

theorem real_answer (c : G.Call) (s : G.Real) (T : Tb G) : (rh G) c (s, T) =
    (lawWith (ro (Hash.law G)) (engine c s) T).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem real_pure {c : G.Call} {s s' : G.Real} {a : Call.Ans G c} (e : lawWith (ro (Hash.law G)) (engine c s) T = .pure ((a, s'), T))
    {r : Call.Ans G c × (G.Real × Tb G)} (hr : r ∈ (lawWith (rh G) (call c) (s, T)).support) : r = (a, s', T) := by
  rw [lawWith_call, real_answer, e, PMF.pure_map] at hr
  simpa using hr

theorem real_hash (z : G.Hash) (s : G.Real) (T : Tb G) : (rh G) (.hash z) (s, T) =
    (ro (Hash.law G) z T).map fun r => (r.1, s, r.2) :=
  ext_mean fun ψ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ((mean_congr _ fun _ _ => mean_pure _ _).trans
    (mean_map _ _ _).symm))

theorem real_advance (L : G.Lay) (v : G.View) (e : G.Str) (s : G.Real) (T : Tb G) :
    lawWith (rh G) (advance (fun z => call (Call.hash z)) L v e) (s, T) =
      (lawWith (ro (Hash.law G)) (advance call L v e) T).map fun r => (r.1, s, r.2) := by
  unfold advance
  cases G.read L (v.len + 1) e with
  | none => exact (PMF.pure_map (fun r : Option G.View × Tb G => (r.1, s, r.2)) (none, T)).symm
  | some m =>
    refine ext_mean fun ψ => (mean_bind _ _ _).trans ?_
    refine Eq.trans ?_ ((mean_map _ _ _).trans (mean_bind _ _ _)).symm
    refine (congrArg (mean · _) (real_hash _ s T)).trans ((mean_map _ _ _).trans ?_)
    exact mean_congr _ fun _ _ => Eq.symm ((mean_pure _ _).trans (mean_pure _ ψ).symm)

theorem opens_of {x : G.Name} {L : G.Lay} {ν : Fin G.T → G.Nonce} (h : G.parse x = some (L, ν)) (j : Fin G.T) :
    opens (L.S j) (ν j) x = some (L, j) := by
  have : ∃ j', L.S j' = L.S j ∧ ν j' = ν j := ⟨j, rfl, rfl⟩
  simp only [Setting.opens, h, Option.bind_some, dif_pos this, L.S.injective this.choose_spec.1]

theorem message_mix {L : G.Lay} {l : Fin G.T} (hl : ¬ Honest L l) (v : G.View) (hid k : G.Table) :
    message L v (hid.mix k) l = message L v k l := by
  rw [message, message, termOf, termOf, points_mix L hl]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  have : ¬ G.Secret (pair L l j) := fun s => hl ((secret_pair L l j).1 s).1
  simp [padOf, Table.mix, pick, this]

theorem toward_mix {L : G.Lay} {l : Fin G.T} (hl : ¬ Honest L l) (v : G.View) (hid k : G.Table) (w : Fin G.T) :
    toward L v (hid.mix k) w l = toward L v k w l := by
  rw [toward, toward, blinded, blinded, points_mix L hl,
    Seeds.Proof.point_congr G.place (p' := fun U => k.blind v.now (group L U) w) fun U hU => ?_]
  · refine congrArg _ (sum_congr rfl fun j _ => ?_)
    have : ¬ G.Secret (pair L l j) := fun s => hl ((secret_pair L l j).1 s).1
    simp [Table.mix, pick, this]
  · have : ¬ G.Secret (group L U) := fun s => hU ((secret_group L U).1 s l hl)
    simp [Table.mix, pick, this]

theorem sum_message (ok : G.Ok) (L : G.Lay) (v : G.View) (t : G.Table) :
    ∑ j, message L v t j = truth L (v.len + 1) v.seen (values L t v.pid) := by
  simp only [message, sum_add_distrib]
  rw [(sums G ok L v t).1, sum_symm msg_add_self _ fun j l => by simp only [padOf, pair_comm L j l], add_zero]

theorem sum_toward (ok : G.Ok) (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T)
    (z : delta L v.seen (values L t v.pid) = 0) : ∑ j ∈ univ.erase w, toward L v t w j = toward L v t w w := by
  have : ∑ j, toward L v t w j = 0 := by
    simp only [toward, sum_add_distrib]
    rw [(sums G ok L v t).2.2.1, z, mul_zero, zero_add,
      sum_symm CharTwo.add_self_eq_zero _ fun j l => by rw [pair_comm L j l]]
  rw [← add_sum_erase _ _ (mem_univ w), add_eq_zero_iff_neg_eq, CharTwo.neg_eq] at this
  exact this.symm

theorem mean_node : mean (unif (G.Dg × G.Coins)) (fun a => ind (IsNode G.node (a.2 G.first))) ≤ 15 / Fintype.card G.F := by
  rw [mean_unif_prod]
  refine mean_le _ fun _ _ => ?_
  rw [mean_redraw G.first]
  simp only [update_self, mean_const]
  refine mean_unif_set (G.node '' Set.Iio 15) 15 ((Set.encard_image_le _ _).trans ?_)
  rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, card_range]

/-- All honest signers hold the view and have sent on it. -/
def Along (p : G.Plan) (hid : G.Table) (ν : Fin G.T → G.Nonce) (v : G.View) (o : Fin G.T → G.Out) (runs : G.Runs) : Prop :=
  IsTrue p.L v.seen (values p.L (hid.mix p.known) v.pid) ∧
    ∀ j, Honest p.L j → runs (p.L.S j) (ν j) = .live p.L j v ∧ o j = send p.L j v (hid.mix p.known)

theorem rounds_le (ok : G.Ok) (hR : G.circ.Reads) (fits : p.Fits) {ν : Fin G.T → G.Nonce} {pid : G.Dg}
    (φ : Option (G.View × (Fin G.T → G.Out)) × (G.Real × Tb G) → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1)
    (h0 : ∀ v o runs T, v.len = last p.L → v.pid = pid → Along p hid ν v o runs → φ (some (v, o), st hid p.known runs T) = 0)
    (n : ℕ) {v : G.View} {o : Fin G.T → G.Out} (e : v.len + n = last p.L) (ep : v.pid = pid) (ha : Along p hid ν v o runs)
    (new : ∀ r g e, v.len < r → T (.chain r g e) = none) :
    mean (lawWith (rh G) (p.rounds ν n v o) (st hid p.known runs T)) φ ≤
      (levels (count p.L) - (v.len - G.circ.depth) : ℕ) * (15 / Fintype.card G.F) := by
  induction n generalizing v o runs T with
  | zero => exact (mean_pure _ _).le.trans ((h0 v o runs T e ep ha).le.trans zero_le)
  | succ n ih =>
    have lt : v.len < last p.L := by omega
    have sum : (∑ j, if Honest p.L j then (o j).msg else message p.L v p.known j) =
        truth p.L (v.len + 1) v.seen (values p.L (hid.mix p.known) v.pid) := by
      rw [← sum_message ok]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [(ha.2 j hj).2, send, if_pos lt]; rfl
      · exact (message_mix hj ..).symm
    set τ := truth p.L (v.len + 1) v.seen (values p.L (hid.mix p.known) v.pid) with hτ
    have kept : keep p.L (v.len + 1) τ = τ := keep_term ..
    have rd := fits.2 _ _ kept
    simp only [Plan.rounds, sum]
    rw [mean_lawWith_seq, real_advance, mean_map, advance_eq, rd]
    simp only [kept]
    rw [mean_map, ro_none _ (new _ _ _ (Nat.lt_succ_self _)), mean_map]
    refine le_trans (mean_mono _ (g' := fun a : G.Dg × G.Coins => ind (IsLevel p.L (v.len + 1) ∧ IsNode G.node (a.2 G.first)) +
      (levels (count p.L) - (v.len + 1 - G.circ.depth) : ℕ) * (15 / Fintype.card G.F)) fun a _ => ?_) ?_
    · by_cases k : IsLevel p.L (v.len + 1) ∧ IsNode G.node (a.2 G.first)
      · rw [ind_pos k]; exact (mean_le_one _ h1).trans le_self_add
      · simp only [if_neg k]
        refine le_trans ?_ le_add_self
        rw [mean_lawWith_seq]
        refine mean_le _ fun r hr => ?_
        obtain ⟨runs', e', hb⟩ := ask_support _ _ (fun j x => x (ν j) = .live p.L j v)
          (fun j b x => x (ν j) = .live p.L j (v.snoc τ a.2 a.1) ∧ b = send p.L j (v.snoc τ a.2 a.1) (hid.mix p.known))
          (fun j hj runs hl r hr => by
            have := real_pure (s' := ⟨hid, some p.known, runs.set (p.L.S j) (ν j) (.live p.L j (v.snoc τ a.2 a.1))⟩)
              (a := send p.L j (v.snoc τ a.2 a.1) (hid.mix p.known)) (by
                simp only [engine, hl, if_pos lt]
                rw [lawWith_seq, advance_eq, sum, rd]
                simp only [kept]
                rw [ro_some _ (update_self ..), PMF.pure_map, PMF.pure_bind]
                simp only [if_neg k]
                rfl) hr
            subst this
            exact ⟨_, _, rfl, set_self .., rfl⟩)
          (fun j hj => (ha.2 j hj).1) r hr
        rw [e', ← snoc_len v τ a.2 a.1]
        refine ih (by rw [snoc_len]; omega) ep ⟨fun r r1 r2 => ?_, fun j hj => (hb j).1 hj⟩ fun r g e lt' => ?_
        · rw [snoc_seen] at r2 ⊢
          rw [List.length_append, List.length_singleton] at r2
          rw [truth, term_append hR _ _ _ _ _ r2]
          rcases r2.eq_or_lt with rfl | r2
          · rw [reply_snoc, seen_length]; rfl
          · rw [reply_append _ _ r1 (by omega)]; exact ha.1 r r1 (by omega)
        · rw [snoc_len] at lt'
          rw [update_of_ne (fun k => by cases k; omega)]
          exact new _ _ _ (by omega)
    · rw [mean_add_const]
      by_cases lv : IsLevel p.L (v.len + 1)
      · have : levels (count p.L) - (v.len - G.circ.depth) = levels (count p.L) - (v.len + 1 - G.circ.depth) + 1 := by
          have := lv.1; have := lv.2; unfold last at this; omega
        rw [this, Nat.cast_succ, add_mul, one_mul, add_comm]
        exact add_le_add_right ((mean_ind_mono _ fun _ _ k => k.2).trans mean_node) _
      · rw [show mean (Hash.law G (.chain (v.len + 1) v.now (p.write (v.len + 1) τ))) _ = 0 from
          (mean_ind_eq_zero _ _).2 fun _ _ k => lv k.1, zero_add]
        exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _

theorem close_passes (ok : G.Ok) (good : G.circ.Good) {ν : Fin G.T → G.Nonce} {v : G.View} {o : Fin G.T → G.Out}
    (e : v.len = last p.L) (ha : Along p hid ν v o runs) :
    ∀ r ∈ (lawWith (rh G) (p.close ν v o) (st hid p.known runs T)).support, p.Passed (hid.mix p.known) (v.pid, r.1) := by
  intro r hr
  have lt : ¬ v.len < last p.L := by omega
  have e' : v.seen.length = last p.L := (seen_length v).trans e
  have z : delta p.L v.seen (values p.L (hid.mix p.known) v.pid) = 0 := by
    have := complete G ok good.1 p.L v.seen _ _ (by rw [e', last]; omega) e'.le ha.1
    rwa [error, if_neg (by omega)] at this
  have out := ((isTrue_iff ok good e' (fun r r1 r2 => by rw [ha.1 r r1 r2]; exact keep_term ..) _ _).1 ha.1).2
  obtain ⟨a, h1, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨runs', e1, hb⟩ := ask_support _ _ (fun j x => x (ν j) = .live p.L j v)
    (fun j _ x => x (ν j) = .passed v.pid (shownCoins v.seen, v.now))
    (fun w hw runs hl r hr => by
      have y : (∑ j ∈ univ.erase w, if Honest p.L j then (o j).targets w else toward p.L v p.known w j) =
          toward p.L v (hid.mix p.known) w w := by
        rw [← sum_toward ok _ _ _ _ z]
        refine sum_congr rfl fun j hj' => ?_
        split_ifs with hj
        · rw [(ha.2 j hj).2, send, if_neg lt]; exact if_neg (ne_of_mem_erase hj').symm
        · exact (toward_mix hj ..).symm
      rw [y] at hr
      have := real_pure (s' := ⟨hid, some p.known, runs.set (p.L.S w) (ν w) (.passed v.pid (shownCoins v.seen, v.now))⟩)
        (a := ()) (by
          simp only [engine, hl, if_neg lt]
          rw [if_pos (by rfl)]
          rfl) hr
      subst this
      exact ⟨_, _, rfl, set_self ..⟩)
    (fun j hj => (ha.2 j hj).1) a h1
  rw [e1] at hr
  obtain ⟨_, -, hc⟩ := ask_support _ _ (fun j x => x (ν j) = .passed v.pid (shownCoins v.seen, v.now))
    (fun j b _ => b = some (shownCoins v.seen, v.now))
    (fun j hj runs hl r hr => by
      have := real_pure (s' := ⟨hid, some p.known, runs⟩) (a := some (shownCoins v.seen, v.now)) (by
        simp only [engine, hl]; rfl) hr
      subst this
      refine ⟨ν j, runs (p.L.S j) (ν j), ?_, rfl⟩
      rw [show runs.set (p.L.S j) (ν j) (runs (p.L.S j) (ν j)) = runs from funext fun i => funext fun ν' => by
        simp only [Runs.set]; split_ifs with k
        · rw [k.1, k.2]
        · rfl])
    (fun j hj => (hb j).1 hj) r hr
  exact ⟨v.now, fun j hj => by rw [out]; exact (hc j).1 hj⟩

theorem passes : Passes := fun G ok good p fits hid => by
  show mean (lawWith (rh G) p.run (⟨hid, none, fun _ _ => .unused⟩, fun _ => none))
    (fun r : _ × G.Real × Tb G => ind (¬ p.Passed (hid.mix p.known) r.1)) ≤ _
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r0 h0 => ?_)
  obtain rfl := real_pure (s' := ⟨hid, some p.known, fun _ _ => .unused⟩) (a := ()) rfl h0
  refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun d hd => ?_)
  obtain ⟨runs, e1, hb⟩ := ask_support (hid := hid) (T := fun _ => none) (runs := fun _ _ => .unused) none
    (fun j => call (Call.draw (p.L.S j))) (fun j x => ∀ ν, x ν = .unused) (fun j b x => ∃ ν, b = some ν ∧ x ν = .drawn)
    (fun j hj runs hl r hr => by
      rw [lawWith_call, real_answer] at hr
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      simp only [engine, Runs.draw] at ha
      rw [if_pos ⟨hj, rfl⟩] at ha
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
      obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hb
      refine ⟨c.1, .drawn, ?_, c.1, rfl, set_self ..⟩
      simp only [hl, if_true, (mem_lawWith_sample.1 hc).2])
    (fun _ _ _ => rfl) d hd
  set ν := fun j => (d.1 j).getD (p.own j) with hν
  have dr : ∀ j, Honest p.L j → runs (p.L.S j) (ν j) = .drawn := fun j hj => by
    obtain ⟨x, a, b⟩ := (hb j).1 hj
    simp only [hν, a, Option.getD_some, b]
  rw [e1]
  dsimp only
  rw [mean_lawWith_call_seq, real_hash, mean_map]
  refine mean_le _ fun y hy => ?_
  rw [mean_lawWith_seq]
  refine mean_le _ fun a ha => ?_
  obtain ⟨runs', e2, hc⟩ := ask_support none (fun j => call (Call.start (p.L.S j) (ν j) (p.name ν)))
    (fun j x => x (ν j) = .drawn)
    (fun j b x => x (ν j) = .live p.L j ⟨y.1, []⟩ ∧ b = some (y.1, send p.L j ⟨y.1, []⟩ (hid.mix p.known)))
    (fun j hj runs hl r hr => by
      have := real_pure (s' := ⟨hid, some p.known, runs.set (p.L.S j) (ν j) (.live p.L j ⟨y.1, []⟩)⟩)
        (a := some (y.1, send p.L j ⟨y.1, []⟩ (hid.mix p.known))) (by
          simp only [engine, hl, if_true, opens_of (fits.1 ν)]
          rw [lawWith_call_seq, ro_some _ (ro_holds hy), PMF.pure_bind]
          rfl) hr
      subst this
      exact ⟨_, _, rfl, set_self .., rfl⟩) dr a ha
  rw [e2, mean_lawWith_seq]
  refine (rounds_le ok good.1 fits (pid := y.1) _ (fun _ => mean_ind_le_one _ _) (fun v o runs T e ep al => ?_) _
    (zero_add _) rfl ⟨fun r r1 r2 => ?_, fun j hj => ⟨((hc j).1 hj).1, by rw [((hc j).1 hj).2]; rfl⟩⟩
    fun r g e _ => ?_).trans (le_of_eq ?_)
  · refine (mean_ind_eq_zero _ _).2 fun r hr => not_not.2 ?_
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
    exact ep ▸ close_passes ok good e al b hb
  · simp [View.seen] at r2; omega
  · rw [(mem_ro _ hy).1, update_of_ne (fun k => by cases k)]
  · simp only [View.len, List.length_nil, Nat.zero_sub, Nat.sub_zero]
    rw [mul_div_assoc', mul_comm]

end Pingo.Engine.Proof
