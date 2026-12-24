import GyreHelped.Proof.Online.Flat
import Common.Tools.Coupled
/-! # With every false opening answered uniformly, the online game is the wrapped game

`toWrapped` passes nonces, attempts and true openings to the wrapped game and answers false openings uniformly. A coupling
of the two runs step by step shows that the online game whose false openings are all answered uniformly is won no more
often than the wrapped game against `toWrapped`. -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open Wrapped (Prep)
open scoped BigOperators ENNReal

section Under
variable (H : Bytes → Out) (expandA : Rho → Mat) (pk : PK) (ans : prep.Ans)

/-- The wrapped parties below `relay`, as one host. -/
def lower : (x : Empty ⊕ Ask) → Kept × prep.State → PMF (Two (fun _ : Empty => Unit) Ask.Reply x × Kept × prep.State) :=
  under (prep.host H pk ans) (relay H expandA)

theorem lower_nonce (d : Vec 6 Fq) (k : Kept) (ws : prep.State) :
    lower H expandA pk ans (.inr (.nonce d)) (k, ws) =
      PMF.pure ((), (k.1 ++ [none], k.2), { ws with nonces := ws.nonces ++ [⟨d, (), false, none⟩] }) := by
  simp only [lower, under, relay]
  erw [lawWith_call_seq, Prep.host_nonce]
  rw [show prep.pub d = PMF.pure () from rfl, PMF.pure_map, PMF.pure_bind]
  erw [lawWith_pure]
  rw [PMF.pure_map]

theorem lower_attempt {n : ℕ} {msg : Bytes} {k : Kept} {ws : prep.State} {r : prep.NonceRec} (hk : k.1[n]? = some none)
    (hw : ws.nonces[n]? = some r) (hsp : r.spent = false) :
    lower H expandA pk ans (.inr (.attempt n msg)) (k, ws) =
      (law (ans ws.attempts.length r.k r.pub () msg (Gyre.Online.muOf H pk msg))).map fun res =>
        (some res.1.1.1, (k.1.set n (some (k.2, res.1.1.1, false)), k.2 + 1), ws.afterAttempt n r msg res) := by
  simp only [lower, under, relay, hk]
  erw [lawWith_call_seq, Prep.host_attempt]
  simp only [hw, hsp, Bool.false_eq_true, if_false, PMF.bind_map]
  refine ext_mean fun g => ?_
  simp only [mean_map, mean_bind, Function.comp_apply]
  refine congrArg _ (funext fun res => ?_)
  exact mean_pure _ _

theorem lower_attempt_none {n : ℕ} {msg : Bytes} {k : Kept} {ws : prep.State} (hk : k.1[n]? ≠ some none) :
    lower H expandA pk ans (.inr (.attempt n msg)) (k, ws) = PMF.pure (none, k, ws) := by
  simp only [lower, under, relay]
  rcases e : k.1[n]? with _ | _ | x
  · erw [lawWith_pure]; rw [PMF.pure_map]
  · exact absurd e hk
  · erw [lawWith_pure]; rw [PMF.pure_map]

theorem lower_reveal_true {n : ℕ} {w1 : Vec 6 (ZMod 16)} {k : Kept} {ws : prep.State} {j : ℕ} {w : Vec 6 (ZMod 16)}
    (hk : k.1[n]? = some (some (j, w, false))) (hw : w1 = w) :
    lower H expandA pk ans (.inr (.reveal n w1)) (k, ws) =
      PMF.pure ((ws.reveal j).1, (k.1.set n (some (j, w, true)), k.2), (ws.reveal j).2) := by
  simp only [lower, under, relay, hk, hw, if_true]
  erw [lawWith_call_seq, Prep.host_reveal]
  rw [PMF.pure_bind]
  erw [lawWith_pure]
  rw [PMF.pure_map]

theorem lower_reveal_false {n : ℕ} {w1 : Vec 6 (ZMod 16)} {k : Kept} {ws : prep.State} {j : ℕ} {w : Vec 6 (ZMod 16)}
    (hk : k.1[n]? = some (some (j, w, false))) (hw : w1 ≠ w) :
    lower H expandA pk ans (.inr (.reveal n w1)) (k, ws) =
      (unif (Vec 5 Fq × Vec 6 Fq)).map fun o => (some (o, none), (k.1.set n (some (j, w, true)), k.2), ws) := by
  simp only [lower, under, relay, hk, hw, if_false]
  erw [lawWith_sample_seq]
  refine ext_mean fun g => ?_
  simp only [mean_map, mean_bind]
  refine congrArg _ (funext fun o => ?_)
  exact mean_pure _ _

theorem lower_reveal_none {n : ℕ} {w1 : Vec 6 (ZMod 16)} {k : Kept} {ws : prep.State}
    (hk : ∀ j w, k.1[n]? ≠ some (some (j, w, false))) :
    lower H expandA pk ans (.inr (.reveal n w1)) (k, ws) = PMF.pure (none, k, ws) := by
  simp only [lower, under, relay]
  rcases e : k.1[n]? with _ | _ | ⟨j, w, _ | _⟩
  · erw [lawWith_pure]; rw [PMF.pure_map]
  · erw [lawWith_pure]; rw [PMF.pure_map]
  · exact absurd e (hk j w)
  · erw [lawWith_pure]; rw [PMF.pure_map]

end Under
/-! ## The coupling -/

/-- Answers false openings of attempts below `τ` uniformly, and the others with the true values. -/
def hybLie (s : Pair) (τ : ℕ) : Lie := fun j v c c' =>
  if j < τ then sample (unif (Vec 5 Fq × Vec 6 Fq)) else pure (atChallenge s c c' v)
/-- The true attempts. -/
def trueAns (H : Bytes → Out) (A : Mat) (s : Pair) : Ans := fun _ d mu => attempt (fixedHash H) A s d mu

/-- What `toWrapped` keeps for a nonce. -/
def keptOf (r : NonceRec) : Option (ℕ × Vec 6 (ZMod 16) × Bool) :=
  r.att.map fun t => (t.index, t.shown.1.1, t.opened.isSome)
/-- The wrapped nonce of a nonce: it is spent once its attempt is opened at its own high bits. -/
def wnOf (r : NonceRec) : prep.NonceRec :=
  ⟨r.d, (), (r.att.map fun t => decide (t.opened = some t.shown.1.1)).getD false, r.att.map AttemptRec.index⟩
/-- The wrapped attempt of an attempt of nonce `n`. -/
def waOf (n : ℕ) (t : AttemptRec) : prep.AttemptRec := ⟨n, t.msg, t.shown.1, t.shown.2, t.sig, false⟩

/-- The two runs agree, with `m` of `N` attempts left. -/
def Sim (N m : ℕ) (os : State) (u : Kept × prep.State) : Prop :=
  os.count + m ≤ N ∧ u.1.2 = os.count ∧ u.2.attempts.length = os.count ∧ u.2.stopped = false ∧
  u.1.1 = os.nonces.map keptOf ∧ u.2.nonces = os.nonces.map wnOf ∧
  (∀ (i : ℕ) (r : NonceRec) (t : AttemptRec), os.nonces[i]? = some r → r.att = some t →
    u.2.attempts[t.index]? = some (waOf i t) ∧ t.msg ∈ os.log) ∧
  ∀ m' ∈ u.2.log, m'.1 ∈ os.log

theorem set_of_get {α : Type} {l : List α} {n : ℕ} {a : α} (h : l[n]? = some a) : l.set n a = l := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split_ifs with h1 h2
  · rw [← h1, h]
  · exfalso; rw [List.getElem?_eq_none (Nat.le_of_not_lt h2)] at h; exact absurd h (by simp)
  · rfl

theorem index_lt {N m : ℕ} {os : State} {u : Kept × prep.State} (hs : Sim N m os u) {i : ℕ} {r : NonceRec}
    {t : AttemptRec} (hr : os.nonces[i]? = some r) (ht : r.att = some t) : t.index < os.count := by
  have h := (hs.2.2.2.2.2.2.1 i r t hr ht).1
  rw [← hs.2.2.1]
  by_contra c; rw [List.getElem?_eq_none (Nat.le_of_not_lt c)] at h; exact absurd h (by simp)

theorem sim_nonce {N m : ℕ} {os : State} {k : Kept} {ws : prep.State} (hs : Sim N m os (k, ws)) (d : Vec 6 Fq) :
    Sim N m { os with nonces := os.nonces ++ [⟨d, none⟩] }
      ((k.1 ++ [none], k.2), { ws with nonces := ws.nonces ++ [⟨d, (), false, none⟩] }) := by
  obtain ⟨hN, hk2, hlen, hst, hk1, hwn, hat, hlog⟩ := hs
  refine ⟨hN, hk2, hlen, hst, ?_, ?_, fun i r t hr ht => ?_, hlog⟩
  · rw [hk1, List.map_append]; rfl
  · rw [hwn, List.map_append]; rfl
  · rcases get_append hr with ⟨-, rfl⟩ | hr
    · simp at ht
    · exact hat i r t hr ht

theorem sim_afterAttempt {N m : ℕ} {os : State} {k : Kept} {ws : prep.State} (hs : Sim N m os (k, ws)) (hm : 1 ≤ m)
    {n : ℕ} {d : Vec 6 Fq} (hn : os.nonces[n]? = some ⟨d, none⟩) (msg mu : Bytes) (y : Shown × Option Sig) :
    Sim N (m - 1) (os.afterAttempt n d msg mu y)
      ((k.1.set n (some (k.2, y.1.1.1, false)), k.2 + 1), ws.afterAttempt n ⟨d, (), false, none⟩ msg (y.1, y.2, false)) := by
  obtain ⟨hN, hk2, hlen, hst, hk1, hwn, hat, hlog⟩ := hs
  simp only [Sim, State.afterAttempt, Prep.State.afterAttempt, List.length_append, List.length_singleton]
  refine ⟨by omega, by rw [hk2], by rw [hlen], hst, ?_, ?_, fun i r t hr ht => ?_, fun m' hm' => ?_⟩
  · rw [List.map_set, hk1, hk2]; rfl
  · rw [List.map_set, hwn, hlen]; rfl
  · rcases get_set hr with ⟨hi, rfl⟩ | ⟨-, hr⟩
    · subst hi
      cases Option.some.inj ht
      refine ⟨?_, List.mem_cons_self⟩
      rw [← hlen, List.getElem?_concat_length]; rfl
    · obtain ⟨h1, h2⟩ := hat i r t hr ht
      have hl : t.index < ws.attempts.length := by
        by_contra c; rw [List.getElem?_eq_none (Nat.le_of_not_lt c)] at h1; exact absurd h1 (by simp)
      exact ⟨by rw [List.getElem?_append_left hl]; exact h1, List.mem_cons_of_mem _ h2⟩
  · rcases List.mem_cons.1 hm' with rfl | hm'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hlog m' hm')

theorem sim_reveal_true {N m : ℕ} {os : State} {k : Kept} {ws : prep.State} (hs : Sim N m os (k, ws)) {n : ℕ}
    {d : Vec 6 Fq} {t : AttemptRec} (hn : os.nonces[n]? = some ⟨d, some t⟩) (ho : t.opened = none) :
    (ws.reveal t.index).1 = some (t.shown.1.2, t.shown.2) ∧ Sim N m (os.opened n d t t.shown.1.1)
      ((k.1.set n (some (t.index, t.shown.1.1, true)), k.2), (ws.reveal t.index).2) := by
  obtain ⟨hN, hk2, hlen, hst, hk1, hwn, hat, hlog⟩ := hs
  obtain ⟨ha, hm⟩ := hat n _ t hn rfl
  have hw : ws.nonces[n]? = some ⟨d, (), false, some t.index⟩ := by
    rw [hwn, List.getElem?_map, hn]; simp [wnOf, ho]
  have e : ws.reveal t.index = (some (t.shown.1.2, t.shown.2), { ws with
      nonces := ws.nonces.set n ⟨d, (), true, some t.index⟩,
      log := (if t.shown.2.isSome then [(t.msg, t.sig)] else []) ++ ws.log, stopped := ws.stopped || false }) := by
    unfold Prep.State.reveal
    rw [ha]
    simp only [waOf, hw]
    simp only [and_self, if_true, Bool.or_false]
    by_cases h : t.shown.2.isSome = true <;> simp [h]
  rw [e]
  refine ⟨rfl, hN, hk2, hlen, by rw [Bool.or_false]; exact hst, ?_, ?_, fun i r t' hr ht' => ?_, fun m' hm' => ?_⟩
  · simp only [State.opened]; rw [List.map_set, hk1]; rfl
  · simp only [State.opened]; rw [List.map_set, hwn]; simp [wnOf]
  · simp only [State.opened] at hr
    rcases get_set hr with ⟨hi, rfl⟩ | ⟨-, hr⟩
    · subst hi; cases Option.some.inj ht'; exact ⟨ha, hm⟩
    · exact hat i r t' hr ht'
  · rw [List.mem_append] at hm'
    rcases hm' with hm' | hm'
    · split_ifs at hm'
      · rw [List.mem_singleton] at hm'; subst hm'; exact hm
      · simp at hm'
    · exact hlog m' hm'

theorem sim_reveal_false {N m : ℕ} {os : State} {k : Kept} {ws : prep.State} (hs : Sim N m os (k, ws)) {n : ℕ}
    {d : Vec 6 Fq} {t : AttemptRec} (hn : os.nonces[n]? = some ⟨d, some t⟩) (ho : t.opened = none)
    {w1 : Vec 6 (ZMod 16)} (hw1 : w1 ≠ t.shown.1.1) :
    Sim N m (os.opened n d t w1) ((k.1.set n (some (t.index, t.shown.1.1, true)), k.2), ws) := by
  obtain ⟨hN, hk2, hlen, hst, hk1, hwn, hat, hlog⟩ := hs
  refine ⟨hN, hk2, hlen, hst, ?_, ?_, fun i r t' hr ht' => ?_, hlog⟩
  · simp only [State.opened]; rw [List.map_set, hk1]; rfl
  · simp only [State.opened]
    rw [List.map_set, hwn]
    refine (set_of_get ?_).symm
    rw [List.getElem?_map, hn]
    simp [wnOf, ho, hw1]
  · simp only [State.opened] at hr
    rcases get_set hr with ⟨hi, rfl⟩ | ⟨-, hr⟩
    · subst hi; cases Option.some.inj ht'; exact hat i _ t hn rfl
    · exact hat i r t' hr ht'

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (pk : PK) (A : Mat) (s : Pair) (N : ℕ)

theorem law_trueAnswer (d : Vec 6 Fq) (msg mu : Bytes) (j : ℕ) :
    law (prep.trueAnswer H A s j d () () msg mu) = (law (attempt (fixedHash H) A s d mu)).map fun y => (y.1, y.2, false) := by
  simp only [Prep.trueAnswer]
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample]
  simp only [Gyre.Online.law_pure]
  rfl

/-- One step of the two runs, coupled. -/
theorem sim_step (x : Empty ⊕ Ask) (os : State) (u : Kept × prep.State) (m : ℕ)
    (hc : (Sum.elim (fun _ => false) Ask.isAttempt x).toNat ≤ m) (hs : Sim N m os u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Sim N (m - (Sum.elim (fun _ => false) Ask.isAttempt x).toNat) r.2 r'.2) 1 0
      (host H pk (trueAns H A s) (hybLie s N) x os) (lower H expandA pk (prep.trueAnswer H A s) x u) := by
  obtain ⟨k, ws⟩ := u
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d =>
    rw [host_nonce, lower_nonce]
    exact Coupled.pure ⟨rfl, by simpa [Ask.isAttempt] using sim_nonce hs d⟩
  | attempt n msg =>
    have hm : 1 ≤ m := by simpa [Ask.isAttempt] using hc
    simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_true]
    by_cases hn : ∃ d, os.nonces[n]? = some ⟨d, none⟩
    · obtain ⟨d, hn⟩ := hn
      have hkn : k.1[n]? = some none := by rw [hs.2.2.2.2.1, List.getElem?_map, hn]; rfl
      have hwn : ws.nonces[n]? = some ⟨d, (), false, none⟩ := by rw [hs.2.2.2.2.2.1, List.getElem?_map, hn]; rfl
      rw [host_attempt H pk _ _ hn, lower_attempt H expandA pk _ hkn hwn rfl]
      rw [law_trueAnswer, PMF.map_comp]
      refine Coupled.map ((Coupled.refl _).mono (fun y y' ey => ?_) le_rfl le_rfl)
      subst ey
      exact ⟨rfl, sim_afterAttempt hs hm hn msg (Gyre.Online.muOf H pk msg) y⟩
    · have hkn : k.1[n]? ≠ some none := fun e => by
        rw [hs.2.2.2.2.1, List.getElem?_map] at e
        obtain ⟨r, hr, e'⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨d, a⟩ := r
        cases a with
        | none => exact hn ⟨d, hr⟩
        | some t => simp [keptOf] at e'
      rw [host_attempt_none H pk _ _ (fun d e => hn ⟨d, e⟩), lower_attempt_none H expandA pk _ hkn]
      refine Coupled.pure ⟨rfl, ?_⟩
      obtain ⟨hN, rest⟩ := hs
      exact ⟨show os.count + (m - 1) ≤ N by omega, rest⟩
  | reveal n w1 =>
    simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_false, Nat.sub_zero]
    by_cases hn : ∃ d t, os.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d, t, hn, ho⟩ := hn
      have hkn : k.1[n]? = some (some (t.index, t.shown.1.1, false)) := by
        rw [hs.2.2.2.2.1, List.getElem?_map, hn]; simp [keptOf, ho]
      by_cases hw : w1 = t.shown.1.1
      · obtain ⟨e1, e2⟩ := sim_reveal_true hs hn ho
        rw [host_reveal_true H pk _ _ hn ho hw, lower_reveal_true H expandA pk _ hkn hw, e1]
        subst hw
        exact Coupled.pure ⟨rfl, e2⟩
      · have hlt : t.index < N := lt_of_lt_of_le (index_lt hs hn rfl) (by have := hs.1; omega)
        rw [host_reveal_false H pk _ _ hn ho hw, lower_reveal_false H expandA pk _ hkn hw]
        have e : law (hybLie s N t.index t.shown.1 (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1)) =
            unif (Vec 5 Fq × Vec 6 Fq) := by
          simp only [hybLie, hlt, if_true]; exact Gyre.Online.law_sample _
        rw [e]
        refine Coupled.map ((Coupled.refl _).mono (fun o o' eo => ?_) le_rfl le_rfl)
        subst eo
        exact ⟨rfl, sim_reveal_false hs hn ho hw⟩
    · have hkn : ∀ j w, k.1[n]? ≠ some (some (j, w, false)) := fun j w e => by
        rw [hs.2.2.2.2.1, List.getElem?_map] at e
        obtain ⟨r, hr, e'⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨d, a⟩ := r
        cases a with
        | none => simp [keptOf] at e'
        | some t =>
          refine hn ⟨d, t, hr, ?_⟩
          cases ho : t.opened with
          | none => rfl
          | some w => simp [keptOf, ho] at e'
      have hn' : ∀ d t, os.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ hn
        | some w => rfl
      rw [host_reveal_none H pk _ _ hn', lower_reveal_none H expandA pk _ hkn]
      exact Coupled.pure ⟨rfl, hs⟩
end Step

section Le
variable (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger H expandA)

theorem sim_start (N : ℕ) : Sim N N State.empty (([], 0), Prep.State.empty) :=
  ⟨by simp [State.empty], rfl, rfl, rfl, rfl, rfl, fun i r t hr => by simp [State.empty] at hr,
    fun m hm => by simp [Prep.State.empty] at hm⟩

/-- **The last hybrid.** With every false opening answered uniformly, the online game is won no more often than the
wrapped game against `toWrapped`. -/
theorem sim_le (a : Rho × Mat) (s : Pair) {N : ℕ} (hN : Starts H expandA B N) :
    val H (PK.of a (image a.2 s)) (trueAns H a.2 s) (hybLie s N) (wins H (PK.of a (image a.2 s)))
        (B (a, image a.2 s)) State.empty ≤
      prep.val H (PK.of a (image a.2 s)) (prep.trueAnswer H a.2 s) (prep.wins H (PK.of a (image a.2 s)))
        (toWrapped H expandA B (a, image a.2 s)) Prep.State.empty := by
  have e : prep.val H (PK.of a (image a.2 s)) (prep.trueAnswer H a.2 s) (prep.wins H (PK.of a (image a.2 s)))
        (toWrapped H expandA B (a, image a.2 s)) Prep.State.empty =
      mean (lawWith (lower H expandA (PK.of a (image a.2 s)) (prep.trueAnswer H a.2 s)) (B (a, image a.2 s))
        (([], 0), Prep.State.empty)) fun r => prep.wins H (PK.of a (image a.2 s)) r.1 r.2.2 := by
    unfold Prep.val toWrapped
    erw [mean_lawWith_map, mean_lawWith_serve]
    rfl
  rw [e]
  have c := Coupled.run (h := host H (PK.of a (image a.2 s)) (trueAns H a.2 s) (hybLie s N))
    (h' := lower H expandA (PK.of a (image a.2 s)) (prep.trueAnswer H a.2 s))
    (Inv := Sim N) (c := fun x => (Sum.elim (fun _ => false) Ask.isAttempt x).toNat) (κ := 1) (δ := 0) le_rfl
    (fun x os u m hc hs => (sim_step H expandA (PK.of a (image a.2 s)) a.2 s N x os u m hc hs).mono (fun _ _ r => r)
      (by rw [one_pow]) (by rw [mul_zero]))
    (Prog.Spent.of_calls (hN (a, image a.2 s))) (sim_start N)
  have := c (fun r => wins H (PK.of a (image a.2 s)) r.1 r.2) (fun r => prep.wins H (PK.of a (image a.2 s)) r.1 r.2.2)
    (fun r => wins_le_one H _ _ _) (fun r r' hr => ?_)
  · unfold val; simpa only [one_pow, one_mul, mul_zero, add_zero] using this
  obtain ⟨e1, m, hs⟩ := hr
  simp only [wins, Prep.wins]
  rw [e1]
  refine mul_le_mul' le_rfl (ind_mono fun h => ⟨fun h' => ?_, hs.2.2.2.1⟩)
  obtain ⟨p, hp, hp1⟩ := List.mem_map.1 h'
  exact h (hp1 ▸ hs.2.2.2.2.2.2.2 p hp)
end Le

end GyreHelped.Online
