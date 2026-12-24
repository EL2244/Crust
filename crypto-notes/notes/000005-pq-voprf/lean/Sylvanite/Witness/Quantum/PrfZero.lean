import Sylvanite.Witness.Quantum.Zero
import Sylvanite.Witness.ServerRefuted
import Sylvanite.Proof.Math.Quantum.AimCount
/-!
The terms of the two searches of `qprf` are zero for an adversary that sends no request and reads no input of H2, with any
number of keys and honest sessions. The second search never stops on such a run; PrfAsk.lean has adversaries with requests.
Also the numbers of the bound, and predictions that win against every simulator.
-/
open ENNReal Function
namespace Sylvanite.Witness.QPrfW
open Final Final.Model Final.Scheme Seeding Bridge Quantum Cost Final.QPrf Suite.QPrf QZero
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000

section calls
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

/-- Every call of the program meets `p`. -/
def Only (p : Q → Prop) : Comp Q R α → Prop
  | .pure _ => True
  | .query q k => p q ∧ ∀ r, Only p (k r)
  | .sample d k => ∀ b ∈ d.support, Only p (k b)

namespace Only
variable {p : Q → Prop} {p' : Q' → Prop}

theorem bind' {c : Comp Q R α} {f : α → Comp Q R β} {I : α → Prop} (h : Only p c) (i : Always I c)
    (hf : ∀ a, I a → Only p (f a)) : Only p (c >>= f) := by
  induction c with
  | pure a => exact hf a i
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r) (i r)⟩
  | sample _ k ih => exact fun b m => ih b (h b m) (i b m)

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : Only p c) (hf : ∀ a, Only p (f a)) : Only p (c >>= f) :=
  h.bind' (any c) fun a _ => hf a

theorem map {c : Comp Q R α} (h : Only p c) (f : α → β) : Only p (f <$> c) := h.bind fun _ => trivial

theorem ask {q : Q} (h : p q) : Only p (ask (R := R) q) := ⟨h, fun _ => trivial⟩

theorem of_cost {w : Q → ℕ} (hw : ∀ q, w q = 0 → p q) {c : Comp Q R α} (h : c.Cost w 0) : Only p c := by
  induction c with
  | pure a => trivial
  | query q k ih => exact ⟨hw q (Nat.le_zero.1 h.of_query.1), fun r => ih r ((h.of_query.2 r).mono (by omega))⟩
  | sample _ k ih => exact fun b _ => ih b (h.of_sample b)

theorem subst {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, p q → Only p' (g q)) {c : Comp Q R α} (h : Only p c) :
    Only p' (c.subst g) := by
  induction c with
  | pure a => trivial
  | query q k ih => exact (hg q h.1).bind fun r => ih r (h.2 r)
  | sample _ k ih => exact fun b m => ih b (h b m)

theorem sim {g : ∀ q, σ → Comp Q' R' (R q × σ)} (hg : ∀ q s, p q → Only p' (g q s)) {c : Comp Q R α}
    (h : Only p c) (s) : Only p' (c.sim g s) := by
  induction c generalizing s with
  | pure a => trivial
  | query q k ih => exact (hg q s h.1).bind fun o => ih _ (h.2 _) _
  | sample _ k ih => exact fun b m => ih b (h b m) s

theorem simE {I : σ → Prop} {g : ∀ q, σ → Comp Q' R' (Option (R q × σ))}
    (hg : ∀ q s, p q → I s → Only p' (g q s) ∧ Always (fun o => ∀ a ∈ o, I a.2) (g q s)) {c : Comp Q R α}
    (h : Only p c) {s} (i : I s) : Only p' (c.simE g s) := by
  induction c generalizing s with
  | pure a => trivial
  | query q k ih =>
    refine (hg q s h.1 i).1.bind' (hg q s h.1 i).2 fun o e => ?_
    cases o; exacts [trivial, ih _ (h.2 _) (e _ rfl)]
  | sample _ k ih => exact fun b m => ih b (h b m) i

theorem forM {ι} {f : ι → Comp Q R Unit} (h : ∀ i, Only p (f i)) (l : List ι) : Only p (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih

theorem stopAt (w : Q → ℕ) {c : Comp Q R α} (h : Only p c) (i) : Always (fun o => ∀ x ∈ o, p x) (stopAt w c i) := by
  induction c generalizing i with
  | pure a => exact nofun
  | sample _ k ih => exact fun b m => ih b (h b m) i
  | query q k ih =>
    unfold Quantum.stopAt
    split
    · exact fun r => ih r (h.2 r) i
    · cases i with
      | zero => rintro _ ⟨⟩; exact h.1
      | succ i => exact fun r => ih r (h.2 r) i
end Only
end calls

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes} {u : ℕ}

/-- Not an input of H2. -/
def Calm (q : TQ C N) : Prop := ∀ c ∈ outside T q, match c with
  | .inl (.h2 ..) => False
  | _ => True

/-- The adversary's own operations: instruments, and queries and reads of calm inputs. -/
def CalmOwn : Op (RB Bytes Block) M ⊕ TQ C N → Prop
  | .inl (.act _) => True
  | .inl (.query q) => ∀ w, ∀ b ∈ q.at' w, Calm T (.inl b)
  | .inr q => Calm T q

/-- No request. -/
def Mute : Srv → Prop
  | .eval .. => False
  | _ => True

/-- For an adversary on strings: no input of H2 is read, and the calls of the game meet `g`. -/
def Quiet {G} (g : G → Prop) : ((Qrom M).E ⊕ Bytes) ⊕ G → Prop
  | .inl (.inl o) => CalmOwn T (.inl o)
  | .inl (.inr b) => Calm T (.inl b)
  | .inr q => g q

def calmF : FQ C N u M → Prop
  | .inl x => CalmOwn T x
  | .inr (.inr (.eval ..)) => False
  | _ => True

def calmI : IQ (C.suite N) u → Prop
  | .hc .. | .hide .. => False
  | _ => True

def calmW : WF C N u M → Prop
  | .inl (s, .inl x) => CalmOwn T x ∧ s.hid = []
  | .inl (_, .inr _) => True
  | .inr z => calmI z

variable (E : (C.suite N).cl.Thin) (K : Keys (C.suite N) u) (i : Fin u)

theorem test_false {s : St (C.suite N) u} (hs : s.hid = []) {q : TQ C N} (h : Calm T q) :
    Always (· = false) ((outside T q).elim (pure false) (testE (M := M) T E K i s)) := by
  cases e : outside T q with
  | none => exact rfl
  | some c =>
    have := h c e
    rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | exact this.elim | exact rfl | skip
    simp only [Option.elim, testE, testHit, St.sess, hs, List.find?_nil]; exact rfl

theorem final_false (two) {x : WF C N u M} (h : calmW T x) : Always (· = false) (finalE T E K i two x) := by
  cases two
  · rcases x with ⟨s, ((I | q) | q) | v⟩ | z
    · exact rfl
    · refine (any _).bind fun j _ => ?_
      cases e : q.at' ((Fintype.equivFin M.W).symm j) with
      | none => exact rfl
      | some b => exact test_false T E K i h.2 (h.1 _ b e)
    · exact test_false T E K i h.2 h.1
    · exact rfl
    · cases z <;> first | exact h.elim | exact rfl
  · rcases x with x | z
    · exact rfl
    · cases z <;> first | exact h.elim | exact rfl

theorem only_forFin {Q R α} {p : Q → Prop} {n} {f : Fin n → Comp Q R α} (h : ∀ j, Only p (f j)) : Only p (Suite.forFin f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h _).bind fun _ => (ih fun j => h _).bind fun _ => trivial

theorem server_calm {y : PQ (C.suite N) u} (h : calmF T (M := M) (.inr (.inr y))) (s) : Only calmI (server K y s) := by
  cases y with
  | eval => exact h.elim
  | value j t x =>
    refine (Only.ask trivial).bind fun r => ?_
    split
    exacts [(Only.ask trivial).map _, trivial]
  | corrupt j =>
    refine Only.map ?_ _
    unfold settle
    refine Only.bind (Only.forM (fun x => Only.bind ?_ fun _ => Only.ask trivial) _) fun _ => by trivial
    unfold chunks; split
    · refine Only.map (only_forFin fun j => ?_) _
      unfold symM; split
      exacts [trivial, (Only.ask trivial).map _]
    · trivial

theorem server_keeps {y : PQ (C.suite N) u} (h : calmF T (M := M) (.inr (.inr y))) {s} (hs : s.hid = []) :
    Always (·.2.hid = []) (server K y s) := by
  cases y with
  | eval => exact h.elim
  | value j t x =>
    refine (any _).bind fun r _ => ?_
    split
    exacts [(any _).map fun _ _ => hs, hs]
  | corrupt j =>
    refine Always.map (P := (·.hid = [])) ?_ fun _ e => e
    unfold settle
    exact (any _).bind fun _ _ => show List.filter _ s.hid = [] by rw [hs]; rfl

theorem wire_calm (x : FQ C N u M) (s) (h : calmF T x) (hs : s.hid = []) :
    Only (calmW T) (wireF K i x s) ∧ Always (fun o => ∀ a ∈ o, a.2.hid = []) (wireF K i x s) := by
  rcases x with x | v | y
  · exact ⟨Only.map (Only.ask (by exact ⟨h, hs⟩)) _, (any _).map fun _ _ => by rintro _ ⟨⟩; exact hs⟩
  · exact ⟨(Only.ask trivial).map _, (any _).map fun _ _ => by rintro _ ⟨⟩; exact hs⟩
  · simp only [wireF]; split
    · exact ⟨trivial, nofun⟩
    · exact ⟨((server_calm T K h s).subst fun z hz => by exact ⟨hz, fun _ => trivial⟩).map _,
        ((server_keeps T K h hs).subst _).map fun _ e => by rintro _ ⟨⟩; exact e⟩

/-- For an adversary in slim form: no input of H2 is read and no request is sent. -/
def slimOk : (Op (RB Bytes Block) M ⊕ TQ C N) ⊕ Srv → Prop := Sum.elim (CalmOwn T) Mute

theorem adv_calm (d) {α} {A : RestS T M α} (h : ∀ ks, Only (slimOk T) (A ks)) (ks sec) :
    Only (calmF T) (advF (u := u) T d A ks sec) := by
  refine (Only.forM (fun _ => Only.ask trivial) _).bind fun _ => (h _).subst fun x hx => ?_
  rcases x with x | q
  · exact Only.ask hx
  refine Only.subst (p := fun | .inr (.inr (.eval ..)) => False | .inr _ => True | .inl _ => False) (fun y hy => ?_) ?_
  · rcases y with y | v | y
    · exact hy.elim
    · exact Only.ask trivial
    · cases y <;> first | exact hy.elim | exact Only.ask trivial
  · cases q with
    | corrupt j => simp only [transC]; cases pos u ks j; exacts [trivial, (Only.ask trivial).map _]
    | value j t x =>
      simp only [transC]; cases pos u ks j; · trivial
      dsimp only [Option.elim]; split
      exacts [(Only.ask trivial).map _, trivial]
    | upkeep => trivial
    | key => trivial
    | eval => exact hx.elim
    | _ => trivial

theorem calm_of {b : Bytes} (h2 : partialInv (h2In C) b = none) : Calm T (.inl b) := by
  intro c hc
  obtain ⟨⟨q, i⟩, e, hd⟩ := Option.bind_eq_some_iff.1 hc
  clear hc
  obtain rfl := of_partialInv e
  rcases q with ((_ | _ | _ | _ | _ | ⟨kid, t, x, F⟩) | _ | _) | _ <;> cases hd <;> try exact True.intro
  exact partialInv_none.1 h2 ⟨(kid, t.1.1, x.1, Params.encF F), rfl⟩

theorem calm_typed {q} (h : isH2 (.inr q : TQ C N) = false) : Calm T (.inr q) := by
  intro c hc
  rcases q with ((_ | _ | _ | _ | _ | _) | _ | _) | _ <;> cases hc <;> first | exact True.intro | cases h

theorem own_calm {α} {c : Comp (TQ C N) (TR C N) α} (h : Only (Calm T) c) :
    Only (slimOk T) (alone (G := Srv) (RG := Srv.Ans ℕ) (Model.hon (M := T.qmodel M) c)) := by
  unfold alone Model.hon
  exact Only.subst (p := CalmOwn T) (fun _ e => Only.ask (by exact e)) (Only.subst (fun _ e => Only.ask (by exact e)) h)

theorem of_touch {α} {c : Comp (TQ C N) (TR C N) α} (h : c.Cost (T.sch.touch T.lst isH2) 0) : Only (Calm T) c := by
  refine Only.of_cost (fun q e => ?_) h
  simp only [touch, ite_eq_right_iff, one_ne_zero, imp_false, Bool.or_eq_true, not_or] at e
  rcases q with b | q
  exacts [calm_of T (by simpa [lastT] using e.1), calm_typed T (by simpa using e.2)]

theorem reply_calm (st) : Only (Calm T) ((echo T.W T.Good).reply st) := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  · trivial
  refine Only.subst (p := fun q => Calm T (.inr q)) (fun _ e => Only.ask e) (Only.map ?_ _)
  unfold Suite.respond; dsimp only; split_ifs
  exacts [trivial, ⟨calm_typed T rfl, fun _ => trivial⟩]

theorem again_calm (pk t r r') : Only (Calm T) ((echo T.W T.Good).again pk t r r') :=
  (Only.subst (p := fun q => Calm T (.inr q)) (fun _ e => Only.ask e) (Only.of_cost (fun q e => calm_typed T (by
    rcases q with ((_ | _ | _ | _ | _ | _) | _ | _) | _ <;> first | rfl | cases e)) (aim_again T.W pk t r r'))).map _

theorem request_calm (j t l k s) : Only (Calm T) (T.sch.slimRequest T.sim (echo T.W T.Good) j t l k s) := by
  refine (of_touch T (T.apart.validate ..)).bind fun ⟨_, o⟩ => ?_
  cases o; · trivial
  refine (of_touch T (T.apart.start ..)).bind fun ⟨_, o⟩ => ?_
  cases o; exacts [trivial, (reply_calm T _).bind fun _ => trivial]

theorem values_ok (j t xs) : Only (slimOk T) (Scheme.values (M := T.qmodel M) (Leak := ℕ) j t xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact (Only.ask trivial).bind fun _ => ih.map _

theorem rest_calm {α} {D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (h : Only (slimOk T) D) (ks) :
    Only (slimOk T) (T.restS D ks) := by
  refine (h.sim (fun x s hx => ?_) _).map _
  rcases x with x | q
  · exact (Only.ask hx).map _
  cases q with
  | key => trivial
  | corrupt j => simp only [slimCall]; split; exacts [(Only.ask trivial).map _, trivial]
  | upkeep j => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).map _]
  | value j t x => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).map _]
  | check j t x y => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).bind fun _ => trivial]
  | eval => exact hx.elim
  | session j t xs b =>
    simp only [slimCall]; cases s.key j; · trivial
    refine (own_calm T ((request_calm T ..).bind fun ⟨⟨_, o⟩, _⟩ => ?_)).bind fun ⟨⟨_, _, _, ok⟩, _⟩ => ?_
    · rcases o with _ | ⟨_, _, _⟩; · trivial
      refine (again_calm T ..).bind fun ⟨_, o⟩ => ?_
      cases o; exacts [trivial, (of_touch T (T.apart.finish ..)).bind fun _ => trivial]
    · cases ok; exacts [trivial, (values_ok T ..).map _]
  | start j t xs =>
    refine own_calm T (Only.map ?_ _)
    cases s.key j; exacts [trivial, request_calm T ..]
  | finish j r =>
    refine own_calm T ?_
    unfold slimFinish; split
    exacts [(of_touch T (T.apart.finish ..)).map _, trivial]

theorem up_calm {G α} {RG RG' : G → Type} {g : G → Prop} (φ : ∀ q, RG q → RG' q) {A : (Qrom M).Adv G RG' α} (h : Only (Quiet T g) A) :
    Only (Sum.elim (CalmOwn T) g) (upA T.β.lower askStr (seeing φ A)) := by
  refine Only.subst (p := Quiet T g) (fun x hx => ?_) (h.subst fun x hx => ?_)
  · rcases x with (o | b) | q <;> exact Only.ask hx
  · rcases x with x | q
    exacts [Only.ask hx, (Only.ask hx).map _]

variable (U : Thin C N) (π) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) (J : Maker C N)

theorem stops_zero {α} {B : RestS T M α} (h : ∀ ks, Only (slimOk T) (B ks)) (u V two m) :
    U.stops T π κ₁ κ₂ J u B V two m = 0 := by
  refine playWith_zero U fun k L => multi_false _ _ _ _ ?_ _
  refine (any _).bind fun _ _ => (any _).bind fun i _ => (any _).bind fun ks _ => (any _).bind fun j _ => ?_
  refine (always_sim (((adv_calm T _ h _ _).simE (wire_calm T _ i) rfl).stopAt _ _) _ _).bind fun o e => ?_
  rcases o with ⟨_ | x, V⟩
  exacts [rfl, final_false T _ _ _ two (e x rfl)]

/-- **Both assumption terms of POPRF are zero** for an adversary, quantum or not, that sends no request and reads no input of H2. -/
theorem prf_zero {Leak} (f : ℕ → Leak) {A : (Qrom M).Adv Srv (Srv.Ans Leak) Bool} (h : Only (Quiet T Mute) A) (u V two m) :
    U.stops T π κ₁ κ₂ J u (T.restS (upA T.β.lower askStr (seeing (Srv.relabel f) A))) V two m = 0 :=
  stops_zero T U π κ₁ κ₂ J (rest_calm T (up_calm T _ h)) u V two m

/-- No request, and no call of the victim's client. -/
def MutePw : Pw → Prop
  | .srv q => Mute q
  | .cli _ => False
  | _ => True

/-- The same for passwords, if the adversary does not call the victim's client either. -/
theorem pw_zero {Leak} (f : ℕ → Leak) (g) {A : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes} (h : Only (Quiet T MutePw) A) (u V two m) :
    U.stops T π κ₁ κ₂ J u (T.restS (pwPlain T.sim g (upA T.β.lower askStr (seeing (Pw.relabel f) A)))) V two m = 0 := by
  refine stops_zero T U π κ₁ κ₂ J (rest_calm T (((up_calm T _ h).sim (fun x s hx => ?_) _).map _)) u V two m
  rcases x with x | q
  · exact Only.map (Only.ask (by exact hx)) _
  cases q with
  | srv q => exact Only.map (Only.map (Only.ask (by exact hx)) _) _
  | cli => exact hx.elim
  | enrol D => simp only [blankVictim, victim]; split; exacts [trivial, fun _ _ => trivial]
  | steal => simp only [blankVictim, victim]; cases s.pw; exacts [trivial, (Only.ask trivial).map _]
  | _ => simp only [blankVictim, victim]; cases s.pw; exacts [trivial, ((Only.ask trivial).map _).map _]

/-! ### The numbers -/

theorem num_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal ≤ b.toReal) : a ≤ b := (toReal_le_toReal ha hb).1 h

set_option exponentiation.threshold 700 in
theorem qaim_le {k : Numbers} (hK : k.K ≤ 16) (a₁ a₂) {e a h s V : ℕ} (he : e ≤ 2 ^ 10) (ha : a ≤ 2 ^ 43) (hh : h ≤ 2 ^ 43)
    (hs : s ≤ 2 ^ 43) (hV : V ≤ 2 ^ 50) :
    k.qaim a₁ a₂ 1 e a h s V ≤ 2 * (a * rt (k.K * a₁) + e * rt (k.K * a₂)) + 1 / 2 ^ 53 := by
  have he' : (e : ℝ≥0∞) ≤ 2 ^ 10 := by exact_mod_cast he
  have ha' : (a : ℝ≥0∞) ≤ 2 ^ 43 := by exact_mod_cast ha
  have hh' : (h : ℝ≥0∞) ≤ 2 ^ 43 := by exact_mod_cast hh
  have hs' : (s : ℝ≥0∞) ≤ 2 ^ 43 := by exact_mod_cast hs
  have hV' : (V : ℝ≥0∞) ≤ 2 ^ 50 := by exact_mod_cast hV
  have r1 : rt (k.K * (a₁ + 2 / 2 ^ num(level))) ≤ rt (k.K * a₁) + 1 / 2 ^ 98 := by
    rw [mul_add]
    refine (rt_add_le ..).trans (add_le_add le_rfl (rt_le_of_le_sq ((mul_le_mul_left hK _).trans ?_)))
    (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
  have r2 : rt (k.K * (e * (h + e) / 2 ^ num(level))) ≤ 1 / 2 ^ 72 := by
    refine rt_le_of_le_sq (le_trans (b := 16 * (2 ^ 10 * (2 ^ 43 + 2 ^ 10) / 2 ^ num(level))) (by gcongr) ?_)
    refine num_le (by finiteness) (by finiteness) ?_
    simp [toReal_add]; norm_num
  have r3 : rekeying 1 h ≤ 1 / 2 ^ 102 := by
    have : ((h + 2 ^ 43 * 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 44 := by exact_mod_cast (by omega : h + 2 ^ 43 * 1 ≤ 2 ^ 44)
    refine le_trans (b := 1 / 2 ^ 103 + 2 ^ 44 / 2 ^ num(digestBits / 2 - 12) + (2 ^ 44) ^ 2 / 2 ^ num(fpBits / 2 - 12))
      (by unfold rekeying; gcongr) ?_
    (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
  have r4 : extracting s V ≤ 1 / 2 ^ 55 + 1 / 2 ^ 100 := by
    have : rt V ≤ 2 ^ 25 := rt_le_of_le_sq (hV'.trans (by norm_num))
    refine le_trans (b := 8 * 2 ^ 43 / 2 ^ num(level / 2) + 2 ^ 50 * 2 ^ 25 / 2 ^ num(digestBits / 2 - 7))
      (by unfold extracting; gcongr) ?_
    (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
  have : k.qaim a₁ a₂ 1 e a h s V ≤ 2 * (a * (rt (k.K * a₁) + 1 / 2 ^ 98) + e * rt (k.K * a₂) + 1 / 2 ^ 72 +
      (a + e) * (1 / 2 ^ 102)) + (1 / 2 ^ 55 + 1 / 2 ^ 100) := by
    unfold Numbers.qaim; simp only [Nat.cast_one, rt_one, mul_one]; gcongr
  refine this.trans (le_trans (b := 2 * (a * rt (k.K * a₁) + e * rt (k.K * a₂)) + (2 * (a * (1 / 2 ^ 98) + 1 / 2 ^ 72 +
      (a + e) * (1 / 2 ^ 102)) + (1 / 2 ^ 55 + 1 / 2 ^ 100))) (le_of_eq (by ring)) (add_le_add le_rfl ?_))
  refine le_trans (b := 2 * (2 ^ 43 * (1 / 2 ^ 98) + 1 / 2 ^ 72 + (2 ^ 43 + 2 ^ 10) * (1 / 2 ^ 102)) + (1 / 2 ^ 55 + 1 / 2 ^ 100))
    (by gcongr) ?_
  refine num_le (by finiteness) (by finiteness) ?_
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num

set_option exponentiation.threshold 700 in
theorem qseen_le (k : Numbers) {n : Count} (h1 : n.key = 1) (h0 : n.session = 0) {V : ℕ} (hV : V ≤ 2 ^ 50) :
    k.qseen n V ≤ 1 / 2 ^ 170 := by
  have hV' : (V : ℝ≥0∞) ≤ 2 ^ 50 := by exact_mod_cast hV
  simp only [Numbers.qseen, Numbers.qmade, derived, h1, h0, Nat.cast_zero, Nat.cast_one, zero_mul, ENNReal.zero_div, zero_add, mul_one]
  refine le_trans (b := (2 ^ 50) ^ 3 / 2 ^ num(digestBits - 16) + 8 * 2 ^ 50 / 2 ^ num(digestBits / 2)) (by gcongr) ?_
  (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)

/-- The bound of POPRF at one key, no session and these counts: the assumption terms and `2^-51`. -/
theorem prf_le {k : Numbers} (hK : k.K ≤ 16) (a₁ a₂) {n : Count} {e a h s V : ℕ} (h1 : n.key = 1) (h0 : n.session = 0)
    (he : e ≤ 2 ^ 10) (ha : a ≤ 2 ^ 43) (hh : h ≤ 2 ^ 43) (hs : s ≤ 2 ^ 43) (hV : V ≤ 2 ^ 50) :
    2 * (k.qaim a₁ a₂ 1 e a h s V + rt n.key / 2 ^ 115) + k.qseen n V ≤
      4 * (a * rt (k.K * a₁) + e * rt (k.K * a₂)) + 1 / 2 ^ 51 := by
  refine (add_le_add (mul_le_mul_right (add_le_add (qaim_le hK a₁ a₂ he ha hh hs hV) le_rfl) _) (qseen_le k h1 h0 hV)).trans ?_
  rw [h1, Nat.cast_one, rt_one]
  refine le_trans (b := 4 * (a * rt (k.K * a₁) + e * rt (k.K * a₂)) + (2 * (1 / 2 ^ 53 + 1 / 2 ^ 115) + 1 / 2 ^ 170))
    (le_of_eq (by ring)) (add_le_add le_rfl ?_)
  refine num_le (by finiteness) (by finiteness) ?_
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num

set_option exponentiation.threshold 700 in
/-- The part `qaim` at one key and larger counts, with both assumption terms zero. -/
theorem qaim_zero_le {k : Numbers} (hK : k.K ≤ 16) {e a h s V : ℕ} (he : e ≤ 2 ^ 10) (ha : a ≤ 2 ^ 74) (hh : h ≤ 2 ^ 74)
    (hs : s ≤ 2 ^ 74) (hV : V ≤ 2 ^ 75) : k.qaim 0 0 1 e a h s V ≤ 1 / 2 ^ 22 := by
  have he' : (e : ℝ≥0∞) ≤ 2 ^ 10 := by exact_mod_cast he
  have ha' : (a : ℝ≥0∞) ≤ 2 ^ 74 := by exact_mod_cast ha
  have hh' : (h : ℝ≥0∞) ≤ 2 ^ 74 := by exact_mod_cast hh
  have hs' : (s : ℝ≥0∞) ≤ 2 ^ 74 := by exact_mod_cast hs
  have hV' : (V : ℝ≥0∞) ≤ 2 ^ 75 := by exact_mod_cast hV
  have r1 : rt (k.K * (0 + 2 / 2 ^ num(level))) ≤ 1 / 2 ^ 98 := by
    rw [zero_add]; refine rt_le_of_le_sq ((mul_le_mul_left hK _).trans ?_); (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
  have r2 : rt (k.K * (e * (h + e) / 2 ^ num(level))) ≤ 1 / 2 ^ 56 := by
    refine rt_le_of_le_sq (le_trans (b := 16 * (2 ^ 10 * (2 ^ 74 + 2 ^ 10) / 2 ^ num(level))) (by gcongr) ?_)
    refine num_le (by finiteness) (by finiteness) ?_
    simp [toReal_add]; norm_num
  have r3 : rekeying 1 h ≤ 1 / 2 ^ 102 := by
    have : ((h + 2 ^ 43 * 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 75 := by exact_mod_cast (by omega : h + 2 ^ 43 * 1 ≤ 2 ^ 75)
    refine le_trans (b := 1 / 2 ^ 103 + 2 ^ 75 / 2 ^ num(digestBits / 2 - 12) + (2 ^ 75) ^ 2 / 2 ^ num(fpBits / 2 - 12))
      (by unfold rekeying; gcongr) ?_
    (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
  have r4 : extracting s V ≤ 1 / 2 ^ 24 + 1 / 2 ^ 100 := by
    have : rt V ≤ 2 ^ 38 := rt_le_of_le_sq (hV'.trans (by norm_num))
    refine le_trans (b := 8 * 2 ^ 74 / 2 ^ num(level / 2) + 2 ^ 75 * 2 ^ 38 / 2 ^ num(digestBits / 2 - 7))
      (by unfold extracting; gcongr) ?_
    (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
  refine le_trans (b := 2 * (2 ^ 74 * (1 / 2 ^ 98) + 1 / 2 ^ 56 + (2 ^ 74 + 2 ^ 10) * (1 / 2 ^ 102)) + (1 / 2 ^ 24 + 1 / 2 ^ 100)) ?_ ?_
  · unfold Numbers.qaim; simp only [Nat.cast_one, rt_one, mul_one, mul_zero, rt_zero, add_zero] at r1 r2 ⊢; gcongr
  refine num_le (by finiteness) (by finiteness) ?_
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num

section
variable {k : Numbers} (hK : k.K ≤ 16) (hb : 90 ≤ k.b) {n : Count} {e a h s : ℕ} (h1 : n.key = 1) (h0 : n.session ≤ 1)
  (h2 : n.start = 0) (hl : n.light 13 ≤ 2 ^ 75) (he : e ≤ 2 ^ 10) (ha : a ≤ 2 ^ 74) (hh : h ≤ 2 ^ 74) (hs : s ≤ 2 ^ 74)
include hb h1 h0 h2 hl

set_option exponentiation.threshold 700 in
theorem qseen_wide : k.qseen n (2 ^ 75) ≤ 1 / 2 ^ 89 := by
  have hl' : (n.light 13 : ℝ≥0∞) ≤ 2 ^ 75 := by exact_mod_cast hl
  have h0' : (n.session : ℝ≥0∞) ≤ 1 := by exact_mod_cast h0
  refine le_trans (b := (1 / 2 ^ 90 : ℝ≥0∞) + 1 * (1 + 2 ^ 96) / 2 ^ 207 + 1 * 2 ^ 75 / 2 ^ 215 + (2 ^ 75 : ℕ) ^ 3 / 2 ^ 432 +
      8 * (1 : ℕ) * (2 ^ 75 : ℕ) / 2 ^ 224) ?_ (num_le (by finiteness) (by finiteness) ?_)
  · simp only [Numbers.qseen, Numbers.qmade, derived, h1, h2, mul_zero, add_zero]; gcongr; norm_num
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one, toReal_natCast]; norm_num

include hK he ha hh hs

/-- The bound of POPRF at one key and at most one watched session, with both terms zero. -/
theorem prf_wide : 2 * (k.qaim 0 0 1 e a h s (2 ^ 75) + rt n.key / 2 ^ 115) + k.qseen n (2 ^ 75) ≤ 1 / 2 ^ 20 := by
  refine (add_le_add (mul_le_mul_right (add_le_add (qaim_zero_le hK he ha hh hs le_rfl) le_rfl) _) (qseen_wide hb h1 h0 h2 hl)).trans ?_
  rw [h1, Nat.cast_one, rt_one]
  refine num_le (by finiteness) (by finiteness) ?_
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num

set_option exponentiation.threshold 700 in
/-- The bound on guessing at these counts. -/
theorem pw_le {p : ℝ≥0∞} (hp : p ≤ 1) :
    (rt p + k.qaim 0 0 1 e a h s (2 ^ 75)) ^ 2 + k.qseen n (2 ^ 75) + k.qvictim n (2 ^ 75) ≤ p + 1 / 2 ^ 20 := by
  have hl' : (n.light 13 : ℝ≥0∞) ≤ 2 ^ 75 := by exact_mod_cast hl
  have r : rt p ≤ 1 := (rt_mono hp).trans_eq rt_one
  have d := qaim_zero_le hK he ha hh hs le_rfl
  have e1 : (rt p + k.qaim 0 0 1 e a h s (2 ^ 75)) ^ 2 ≤ p + (2 * 1 * (1 / 2 ^ 22) + (1 / 2 ^ 22) ^ 2) := by
    rw [add_sq, rt_sq, add_assoc]; gcongr
  have e2 := qseen_wide hb h1 h0 h2 hl
  have e3 : k.qvictim n (2 ^ 75) ≤ 35 * (2 ^ 75) ^ 2 / 2 ^ 202 + (2 ^ 75 : ℕ) ^ 3 / 2 ^ 432 := by
    simp only [Numbers.qvictim, Numbers.qsessions, h2, Nat.cast_zero, zero_mul, ENNReal.zero_div, zero_add, add_zero]; gcongr
  refine (add_le_add (add_le_add e1 e2) e3).trans ?_
  rw [add_assoc, add_assoc]; gcongr
  refine num_le (by finiteness) (by finiteness) ?_
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one, toReal_natCast]; norm_num
end

/-! ### Calm strings -/

theorem calm_short {b : Bytes} (h : b.length ≤ 64) : Calm T (.inl b) := by
  refine calm_of T (partialInv_none.2 fun ⟨k, e⟩ => ?_)
  have : 64 < (h2In C k).length := by simp [h2In, Hash.frame, Fips202.length_bytesOfLane]; omega
  exact (e ▸ this).not_ge h

/-! ### Attackers -/

theorem aims_of_hashes {G RG α} {A : (Qrom M).Adv G RG α} {n} (h : Model.Hashes A n) : Final.Aims A n := by
  refine Comp.Cost.mono_weight (fun x => ?_) h
  rcases x with ((_ | _) | b) | _
  exacts [le_rfl, le_rfl, by dsimp only [Sum.elim_inl, Sum.elim_inr]; split <;> omega, le_rfl]

section wins
variable {Leak Q' : Type} {R' : Q' → Type} {M' : Model Q' R'} (f : ℕ → Leak) (S : Scheme Bytes (RB Bytes Block) ℕ)

theorem seeing_offline (g p) : seeing (Srv.relabel f) (predict (offline (M := Rom) g) p) = predict (offline g) p := by
  simp only [predict, offline, seeing_bind, seeing_call, bind_map_left]
  congr 1
  congr 1; funext ⟨_, o⟩; cases o
  exacts [rfl, seeing_alone ..]

theorem seeing_viaTag {τ} (t) (a : _ → _ → Comp _ _ (Option (_ × τ))) (b p) :
    seeing (Srv.relabel f) (predict (viaTag (M := Rom) t a b) p) = predict (viaTag t a b) p := by
  simp only [predict, viaTag, seeing_bind, seeing_call, bind_map_left]
  congr 1
  congr 1; funext ⟨_, o⟩; cases o; · rfl
  simp only [Srv.relabel, seeing_bind, seeing_alone]
  congr 1; funext o; cases o; · rfl
  simp only [seeing_bind, seeing_call, bind_map_left]
  congr 1; funext ⟨_, o⟩; cases o
  exacts [rfl, seeing_alone ..]

theorem offline_free (g n p) : Calls (offline (M := Rom) (Leak := Leak) g) (touches n p) 0 :=
  .bind' (m := 0) (Comp.Cost.ask _) (fun k => by split; exacts [calls_alone _ _, .pure _ _]) le_rfl

theorem viaTag_free {τ} (t) (a : _ → _ → Comp _ _ (Option (_ × τ))) (b p) :
    Calls (viaTag (M := Rom) (Leak := Leak) t a b) (touches 0 p) 0 := by
  refine .bind' (m := 0) (Comp.Cost.ask _) (fun k => ?_) le_rfl
  split
  swap; · exact .pure _ _
  refine .bind' (m := 0) (calls_alone _ _) (fun a => ?_) le_rfl
  split
  swap; · exact .pure _ _
  refine .bind' (m := 0) (Comp.Cost.ask _) (fun r => ?_) (by simp [touches])
  split
  exacts [calls_alone _ _, .pure _ _]

set_option exponentiation.threshold 500 in
/-- A prediction that wins in the ROM wins in the QROM, whatever is shown and against every simulator. -/
theorem wins_of {c : Rom.Adv Srv (Srv.Ans ℕ) (Option Bytes)} {c' : Rom.Adv Srv (Srv.Ans Leak) (Option Bytes)} {p}
    (e : seeing (Srv.relabel f) (predict c' p) = predict c p) (h : Calls c (touches S.nOut p) 0)
    (h' : Calls c' (touches S.nOut p) 0) (hμ : ∀ y, S.out y ≤ 1 / 2 ^ num(digestBits)) (X : Simulator Rom Rom ℕ)
    (w : 1 - 1 / 2 ^ 70 ≤ S.poprfAdv X (predict c p)) (Y : Simulator (Qrom M) M' Leak) :
    1 - 1 / 2 ^ 70 ≤ S.real (predict c p) true ∧
    1 / 2 ≤ (S.mapLeak f).poprfAdv Y (ofRomAdv M (predict c' p)) := by
  have r : 1 - 1 / 2 ^ 70 ≤ S.real (predict c p) true := by
    rcases le_sup_iff.1 w with w | w
    · exact w.trans tsub_le_self
    · refine absurd (w.trans (tsub_le_self.trans (ideal_predict S X h hμ))) (not_le.2 ?_)
      refine lt_of_lt_of_le ?_ (Counts.half_le (by omega))
      rw [← toReal_lt_toReal (by finiteness) (by finiteness)]; simp; norm_num
  refine ⟨r, ?_⟩
  have := predict_le_poprf (S.mapLeak f) (restrict M Y) h' hμ
  rw [real_mapLeak, e, ← poprfAdv_ofRomAdv] at this
  refine le_trans ?_ (tsub_le_iff_right.2 (r.trans this))
  refine ENNReal.le_sub_of_add_le_right (by finiteness) (ENNReal.le_sub_of_add_le_right (by finiteness) ?_)
  (refine num_le (by finiteness) (by finiteness) ?_; (repeat rw [toReal_add (by finiteness) (by finiteness)]); simp [toReal_add]; try norm_num)
end wins

theorem quiet_three {Leak} : Only (Quiet T (M := M) Mute)
    (ofRomAdv M (predict (offline (M := Rom) (Leak := Leak) (Live.askThree C [] [])) (0, [], []))) := by
  refine ⟨trivial, fun ⟨_, o⟩ => ?_⟩
  cases o
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨calm_of T (Live.three_not_last (List.length_take_le ..) (by simp) (by simp)), fun _ => ⟨trivial, fun _ => trivial⟩⟩

theorem pwAdv_ofRomAdv {Leak} (S : Scheme Bytes (RB Bytes Block) Leak) (g p) (A : Rom.Adv Pw (Pw.Ans Leak) Bytes) :
    S.pwAdv g p (ofRomAdv M A) = S.pwAdv g p A := by
  rw [pwAdv, pwAdv, ← real_ofRomAdv M S (S.pw g p A), Scheme.pw, Scheme.pw, wrap_ofRomAdv M S.victim S.victim fun q s => ?_, ofRomAdv, ofRomAdv,
    subst_bind]
  · rfl
  cases q with
  | srv => rfl
  | enrol => simp only [victim]; split <;> rfl
  | cli => simp only [victim, ofRomAdv, subst_map, alone, Model.hon, subst_subst]; rfl
  | _ => simp only [victim]; cases s.pw <;> rfl

theorem seeing_watcher {Leak} (f : ℕ → Leak) (g : Leak → ℕ) (S : Scheme Bytes (RB Bytes Block) ℕ) (D t l) :
    seeing (Pw.relabel f) (seeing (Pw.relabel g) (watcher (M := Rom) S D t l)) = watcher S D t l := by
  simp only [watcher, seeing_bind, seeing_call, seeing_map, bind_map_left]
  congr 1; funext ⟨_, o⟩; cases o; · rfl
  simp only [Pw.relabel, Srv.relabel, seeing_bind, seeing_call, seeing_map, seeing_alone, bind_map_left]

theorem quiet_of {Leak Leak'} (φ : Leak' → Leak) {A : Rom.Adv Pw (Pw.Ans Leak) Bytes}
    (h : A.Cost (fun | .inl (.inr b) => lastW (fun b => T.lst.parse (.inl b)) b | .inr (.srv (.eval ..)) | .inr (.cli _) => 1 | _ => 0) 0) :
    Only (Quiet T (M := M) MutePw) (ofRomAdv M (seeing (Pw.relabel φ) A)) := by
  refine Only.subst (p := Sum.elim (Sum.elim (fun _ => True) fun b => Calm T (.inl b)) MutePw) (fun x e => ?_)
    (Only.subst (fun x e => ?_) (Only.of_cost (p := Sum.elim (Sum.elim (fun _ => True) fun b => Calm T (.inl b)) MutePw) (fun x e => ?_) h))
  · rcases x with (x | b) | q
    exacts [x.elim, Only.ask e, Only.ask e]
  · rcases x with x | q
    exacts [Only.ask e, (Only.ask e).map _]
  · rcases x with (x | b) | ((_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> first | exact True.intro | cases e | skip
    exact calm_of T (by simpa [lastW, lastT] using e)

end Sylvanite.Witness.QPrfW
