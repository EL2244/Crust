import Faest.Spec.IdealSearch
import Faest.Proof.IdealPrg
/-! The theorems `BudgetsCount` and `KeySearch`. -/
namespace Faest.Ideal.Search
open Prog hiding pure bind
open Ow Pk
variable {κ n : Nat} {α : Type}

theorem nodup_eraseDups (l : List (BitVec κ)) : l.eraseDups.Nodup := by
  generalize h : l.length = m
  induction m using Nat.strongRecOn generalizing l with
  | _ m ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      simp at h; omega

theorem distinct_iff (l : List (BitVec κ)) (p : Nat) :
    l.eraseDups.length ≤ p ↔ ∃ s : List (BitVec κ), s.length ≤ p ∧ ∀ k ∈ l, k ∈ s := by
  refine ⟨fun h => ⟨_, h, fun _ h => List.mem_eraseDups.2 h⟩, fun ⟨s, h1, h2⟩ => Nat.le_trans ?_ h1⟩
  have := lsum_ind_le_length (nodup_eraseDups l) (p := fun _ => True) (s := s) fun a h _ => h2 a (List.mem_eraseDups.1 h)
  rw [ind_true trivial, lsum_const, Rat.mul_one] at this
  exact Rat.natCast_le_natCast.1 this

def calls (cs : List (CipherQ κ n)) : Pr κ n (List (BitVec n)) :=
  mapList (fun c => ask (S := Sig.empty.cipher κ n) (.inr c)) cs

theorem calls_cons (c : CipherQ κ n) (cs) (f : List (BitVec n) → Pr κ n α) : (calls (c :: cs)).bind f =
    .query (.inr c) fun a => (calls cs).bind fun as => f (a :: as) := by
  simp only [calls, mapList, ask, query_bind, pure_bind', bind_assoc']

theorem callsAt_calls (cs : List (CipherQ κ n)) (f : List (BitVec n) → α) (k p) :
    ((calls cs).bind fun a => .pure (f a)).CallsAt k p ↔ cs.countP (·.key == k) ≤ p := by
  induction cs generalizing p f with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | cons c cs ih =>
    rw [calls_cons, CallsAt, atMost_query, List.countP_cons]
    simp only [Sum.elim_inr]
    have ih' (a q) := ih (fun as => f (a :: as)) q
    simp only [CallsAt] at ih'
    simp only [ih', forall_const]
    split <;> simp_all <;> omega

theorem kb_calls (cs : List (CipherQ κ n)) (f : List (BitVec n) → α) (out : α → List (BitVec κ)) (p ks) :
    KB out p ((calls cs).bind fun a => .pure (f a)) ks ↔ ∀ as : List (BitVec n), as.length = cs.length →
      (out (f as) ++ ((cs.map (·.key)).reverse ++ ks)).eraseDups.length ≤ p := by
  induction cs generalizing f ks with
  | nil =>
    refine ⟨fun h as e => ?_, fun h => h [] rfl⟩
    cases as with
    | nil => exact h
    | cons => cases e
  | cons c cs ih =>
    rw [calls_cons]
    show (∀ a, KB out p ((calls cs).bind fun as => .pure (f (a :: as))) (c.key :: ks)) ↔ _
    simp only [ih, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ⟨fun h as e => ?_, fun h a as e => h _ (by simp [e])⟩
    cases as with
    | nil => cases e
    | cons a as => exact h a as (by simpa using e)

theorem keys_calls (cs : List (CipherQ κ n)) (f : List (BitVec n) → α) (out : α → List (BitVec κ)) {l : List (BitVec κ)}
    (h1 : ∀ c ∈ cs, c.key ∈ l) (h2 : ∀ as, ∀ k ∈ out (f as), k ∈ l) :
    ((calls cs).bind fun a => .pure (f a)).Keys out l.length :=
  (kb_calls cs f out _ []).2 fun as _ => (distinct_iff _ _).2 ⟨l, Nat.le_refl _, fun k hk => by
    simp only [List.append_nil, List.mem_append, List.mem_reverse, List.mem_map] at hk
    rcases hk with hk | ⟨c, hc, rfl⟩
    · exact h2 _ _ hk
    · exact h1 _ hc⟩

theorem given_calls (cs : List (CipherQ κ n)) (f : List (BitVec n) → α) (E) :
    ((calls cs).bind fun a => .pure (f a)).given E = .pure (f (cs.map E.answer)) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih => rw [calls_cons, given_query, ih fun as => f (E.answer c :: as)]; rfl

/-- The cipher as far as the answers `as` to the calls `cs` give it. -/
def known (cs : List (CipherQ κ n)) (as : List (BitVec n)) (k : BitVec κ) (x : BitVec n) : BitVec n :=
  (((cs.zip as).find? fun ca => ca.1.key == k && ca.1.blk == x).map (·.2)).getD 0

theorem known_eq {cs : List (CipherQ κ n)} (hf : ∀ c ∈ cs, c.fwd = true) (E : Cipher κ n) {k x}
    (h : ⟨true, k, x⟩ ∈ cs) : known cs (cs.map E.answer) k x = E.enc k x := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    simp only [known, List.map_cons, List.zip_cons_cons, List.find?_cons]
    split
    · rename_i e
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      simp [Cipher.answer, hf c (.head _), e.1, e.2]
    · rename_i e
      rcases List.mem_cons.1 h with rfl | h
      · simp at e
      · exact ih (fun c h => hf c (.tail _ h)) h

variable (C : Ctx) (β : Nat)

def qs (l : List C.Key) (x : BitVec C.P.nx) : List (CipherQ C.P.lam C.P.nx) :=
  if C.P.em then l.map fun k => ⟨true, x.setWidth _, k.setWidth _⟩
  else l.flatMap fun k => (aes_pts β x).map fun z => ⟨true, k, z⟩

def tries (l : List C.Key) (g : PK C.P → (C.Key → BitVec C.P.ny) → α) : C.PkAdv α := fun pk =>
  (calls (qs C β l pk.x)).bind fun as => .pure (g pk (C.owfOf β (known (qs C β l pk.x) as) pk.x))

theorem owf_known (l : List C.Key) (x) (E : Cipher C.P.lam C.P.nx) {k} (hk : k ∈ l) :
    C.owfOf β (known (qs C β l x) ((qs C β l x).map E.answer)) x k = C.owfOf β E.enc x k := by
  have hf : ∀ c ∈ qs C β l x, c.fwd = true := by
    intro c hc; unfold qs at hc
    split at hc <;> simp only [List.mem_map, List.mem_flatMap] at hc
    · obtain ⟨_, _, rfl⟩ := hc; rfl
    · obtain ⟨_, _, _, _, rfl⟩ := hc; rfl
  unfold Ctx.owfOf
  split
  · rename_i h
    rw [known_eq hf E (by unfold qs; rw [ite_eq_left h]; exact List.mem_map.2 ⟨k, hk, rfl⟩)]
  · rename_i h
    congr 2
    refine List.map_congr_left fun b hb => known_eq hf E ?_
    unfold qs; rw [ite_eq_right h]
    exact List.mem_flatMap.2 ⟨k, hk, List.mem_map.2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩⟩

theorem within (l : List C.Key) (g : PK C.P → (C.Key → BitVec C.P.ny) → α) (out : α → List C.Key)
    (h : ∀ pk F, ∀ k ∈ out (g pk F), k ∈ l) (pk) :
    if C.P.em then (tries C β l g pk).CallsAt (pk.x.setWidth _) l.length else (tries C β l g pk).Keys out l.length := by
  split
  · rename_i e
    refine (callsAt_calls _ _ _ _).2 (Nat.le_trans List.countP_le_length ?_)
    simp [qs, e]
  · rename_i e
    refine keys_calls _ _ _ (fun c hc => ?_) fun as => h _ _
    unfold qs at hc; rw [ite_eq_right e] at hc
    simp only [List.mem_map, List.mem_flatMap] at hc
    obtain ⟨_, h, _, _, rfl⟩ := hc; exact h

/-- An event that holds whenever the key is in `l`. -/
theorem hit (hl : 2 ≤ C.P.lam) {l : List C.Key} (hn : l.Nodup) (hs : ∀ k ∈ l, k ∈ keyList C.P.lam)
    (g : C.Key × PK C.P → Rat) (h0 : ∀ kp, 0 ≤ g kp) (h1 : ∀ k ∈ l, ∀ x, 1 ≤ g (k, ⟨x, C.owf x k⟩)) :
    (l.length : Rat) / (3 / 4 * 2 ^ C.P.lam) ≤ (C.keyGen (S := Sig.empty)).expect g := by
  rw [keyGen_eq, keyList_length hl]
  refine le_avg fun x => div_le_div_right' (Rat.le_of_lt (Rat.mul_pos (by decide +kernel) (Rat.pow_pos (by decide)))) ?_
  refine Rat.le_trans ?_ (lsum_le_of_subset hn hs fun _ _ => h0 _)
  rw [← Rat.mul_one (l.length : Rat), ← lsum_const]
  exact lsum_mono fun k hk => h1 k hk x

theorem keyList_low {l : Nat} {k} (h : k ∈ keyList l) : (k.getLsbD 0 && k.getLsbD 1) = false := by
  obtain ⟨⟨t, hi⟩, -, rfl⟩ := List.mem_map.1 h
  have := t.isLt
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem icm_ge {f : Cipher κ n → Rat} {c} (h : ∀ E, c ≤ f E) : c ≤ icm f :=
  le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun E _ => h E

def inv (l : List C.Key) : C.PkAdv C.Key := tries C β l fun pk F => (l.find? (F · == pk.y)).getD (l.headD 0)
def dist (l : List C.Key) : C.PkAdv Bool := tries C β l fun pk F => l.any (F · == pk.y)

theorem ow (hl : 2 ≤ C.P.lam) {l : List C.Key} (hn : l.Nodup) (hs : ∀ k ∈ l, k ∈ keyList C.P.lam) :
    (l.length : Rat) / (3 / 4 * 2 ^ C.P.lam) ≤ C.owCipher β (inv C β l) := by
  refine icm_ge fun E => ?_
  simp only [Ctx.advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, inv, tries, given_calls]
  refine hit { C with owf := C.owfOf β E.enc } hl hn hs _ (fun _ => ind_nonneg _) fun k hk x => ?_
  rw [ind_true]; exact Rat.le_refl
  cases e : l.find? _ with
  | none => exact absurd (by simpa using owf_known C β l x E hk) (List.find?_eq_none.1 e k hk)
  | some k' =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    rw [owf_known C β l x E h1] at h2
    simp only [Ctx.validKey, Option.getD_some, keyList_low (hs _ h1), Bool.not_false, Bool.true_and]
    exact h2

theorem sub_mono {a b c d : Rat} (h : a ≤ c) (h' : d ≤ b) : a - b ≤ c - d := by grind

theorem prg (hl : 2 ≤ C.P.lam) {l : List C.Key} (hn : l.Nodup) (hs : ∀ k ∈ l, k ∈ keyList C.P.lam) {y : Rat}
    (hy : ∀ (E' : Cipher C.P.lam C.P.nx) x k k', icm (fun E => ind (C.owfOf β E.enc x k' = C.owfOf β E'.enc x k)) ≤ y) :
    (l.length : Rat) / (3 / 4 * 2 ^ C.P.lam) - l.length * y ≤ C.prgGap β (dist C β l) := by
  simp only [Ctx.prgGap, prob_eq, expect_bind, expect_pure, dist, tries, given_calls]
  refine sub_mono (icm_ge fun E => ?_) (expect_le _ fun E' => ?_)
  · refine hit { C with owf := C.owfOf β E.enc } hl hn hs _ (fun _ => ind_nonneg _) fun k hk x => ?_
    rw [ind_true]; exact Rat.le_refl
    exact List.any_eq_true.2 ⟨k, hk, by simpa using owf_known C β l x E hk⟩
  · rw [icm, expect_comm]
    refine expect_le_on (P := fun kp : C.Key × PK C.P => kp.2.y = C.owfOf β E'.enc kp.2.x kp.1) ?_ fun kp h => ?_
    · exact fun _ _ _ => rfl
    refine Rat.le_trans (expect_mono _ fun E => Rat.le_trans (ind_mono fun e => ?_)
      (ind_exists_le l fun k' => C.owfOf β E.enc kp.2.x k' = C.owfOf β E'.enc kp.2.x kp.1)) ?_
    · obtain ⟨k', hk, e⟩ := List.any_eq_true.1 e
      rw [owf_known C β l _ E hk, h] at e
      exact ⟨k', hk, by simpa using e⟩
    · rw [expect_lsum, ← lsum_const]
      exact lsum_mono fun k' _ => hy E' _ _ _

theorem point_em {l nx ny : Nat} (h1 : nx = l) (h2 : ny = l) (x : BitVec nx) (k : BitVec l) (y : BitVec ny) :
    icm (fun E : Cipher l nx => ind ((E.enc (x.setWidth _) (k.setWidth _) ^^^ k.setWidth _).setWidth ny = y)) ≤
      1 / 2 ^ l := by
  subst h1; subst h2
  simp only [BitVec.setWidth_eq]
  rw [← cexp_nil]
  refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun e => ?_) (aes_one k [y ^^^ k] [] x WF.nil nofun)
  rw [← e, xor_cancel]; rfl

theorem point_aes (hem : C.P.em = false) (hny : C.P.ny = β * C.P.nx) {y : Rat}
    (hy : ∀ x ys (t : Tab C.P.lam C.P.nx) k, WF t → (∀ e ∈ t, e.k ≠ k) →
      cexp t (fun E => ind ((aes_pts β x).map (E.enc k) = ys)) ≤ y) (E' : Cipher C.P.lam C.P.nx) (x k k') :
    icm (fun E => ind (C.owfOf β E.enc x k' = C.owfOf β E'.enc x k)) ≤ y := by
  have ho (E : Cipher C.P.lam C.P.nx) (x k) :
      C.owfOf β E.enc x k = ofBits _ (bitsL ((aes_pts β x).map (E.enc k))) := by
    simp [Ctx.owfOf, hem, aes_pts, Function.comp_def]
  rw [← cexp_nil]
  refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun h => ?_) (hy x ((aes_pts β x).map (E'.enc k)) [] k' WF.nil nofun)
  have := congrArg toBits h
  rw [ho, ho, toBits_ofBits (by simp [hny, aes_pts]), toBits_ofBits (by simp [hny, aes_pts])] at this
  exact bitsL_inj (by simp) this

end Faest.Ideal.Search

namespace Faest
open Ideal Ideal.Ow Ideal.Search

theorem budgetsCount : BudgetsCount := fun _ _ cs o k p => by
  refine ⟨callsAt_calls cs (fun _ => o) k p, (kb_calls cs (fun _ => o) id p []).trans ?_⟩
  simp only [distinct_iff, id, List.append_nil, List.mem_append, List.mem_reverse]
  exact ⟨fun h => h (List.replicate cs.length 0) (by simp), fun h _ _ => h⟩

theorem keySearch : KeySearch := fun s T b p h0 hp => by
  have hx : 2 ≤ s.params.lam ∧ (s.params.em = true → s.params.nx = s.params.lam ∧ s.params.ny = s.params.lam) ∧
      (s.params.em = false → s.params.nx = 128 ∧ s.params.ny = s.owf.beta * s.params.nx ∧
        s.owf.beta = if s.params.lam = 128 then 1 else 2) := by
    clear hp T; cases s <;> decide
  generalize s.owf.beta = β at *
  have hP : (faest s T b).P = s.params := rfl
  rw [← hP] at hx
  generalize faest s T b = C at *
  obtain ⟨hl, he, ha⟩ := hx
  obtain ⟨l, hn, hs, rfl⟩ : ∃ l : List C.Key, l.Nodup ∧ (∀ k ∈ l, k ∈ keyList C.P.lam) ∧ l.length = p := by
    refine ⟨(keyList _).take p, (keyList_nodup hl).sublist (List.take_sublist _ _), fun _ => List.mem_of_mem_take, ?_⟩
    rw [List.length_take, keyList_card, card_prod, card_fin, card_bitVec]
    have := pow_split hl
    omega
  refine ⟨⟨inv C β l, within C β l _ _ fun pk F k hk => ?_, ow C β hl hn hs⟩,
    dist C β l, within C β l _ _ nofun, ?_⟩
  · rw [List.mem_singleton.1 hk]
    cases e : l.find? _ with
    | some k' => exact List.mem_of_find?_eq_some e
    | none => cases l with
      | nil => cases h0
      | cons => exact .head _
  · rw [Rat.div_def _ (ite ..)]
    refine prg C β hl hn hs ?_
    cases hem : C.P.em
    · obtain ⟨h1, h2, h3⟩ := ha hem
      by_cases h : C.P.lam = 128
      · rw [ite_eq_left h] at h3; subst h3
        rw [ite_eq_left (.inr h), show ((2 : Rat) ^ C.P.lam)⁻¹ = 1 / 2 ^ C.P.nx by rw [h, h1]; decide +kernel]
        exact point_aes C 1 hem h2 fun x => aes_one _
      · rw [ite_eq_right h] at h3; subst h3
        rw [ite_eq_right (by simp [h]), show ((2 : Rat) ^ 128 * (2 ^ 128 - 1))⁻¹ = 1 / 2 ^ C.P.nx * (1 / (2 ^ C.P.nx - 1)) by
          rw [h1]; decide +kernel]
        refine point_aes C 2 hem h2 fun x => aes_two (by rw [h1]; decide) fun e => ?_
        have := congrArg BitVec.toNat ((BitVec.xor_right_inj x).1 e)
        simp only [BitVec.toNat_ofNat, h1] at this
        omega
    · intro E' x k k'
      rw [ite_eq_left (.inl rfl), ← Rat.one_mul (_⁻¹), ← Rat.div_def]
      simp only [Ctx.owfOf, hem, ite_true]
      exact point_em (he hem).1 (he hem).2 ..

end Faest
