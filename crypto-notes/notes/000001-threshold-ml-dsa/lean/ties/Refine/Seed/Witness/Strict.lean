import Refine.Seed.Witness.Votes

/-! # Stand-ins under which the checks can refuse -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof

/-- The words g 0 to g (n - 1). -/
def tabled (g : ℕ → U16) (n : Usize) : alloc.vec.Vec U16 := .from ((List.range n.val).map g) (by simp; scalar_tac)
theorem tabled_val (g n) : (tabled g n).val = (List.range n.val).map g := by simp [tabled]
/-- n copies of a byte. -/
def copies (x : U8) (n : Usize) : alloc.vec.Vec U8 := .from (List.replicate n.val x) (by rw [List.length_replicate]; scalar_tac)
theorem copies_val (x n) : (copies x n).val = List.replicate n.val x := by simp [copies]

/-- As standIn, but for five calls. The digest of a post repeats its sender's number. A signature repeats the first byte
of its message, and passes only on a message that begins with this byte. The pair of party j under a key that does not
begin with j ends in 2. The weights are 1 and then zeros. -/
abbrev strict (sk : mldsa.sign.SigningKey) (vk : mldsa.verify.PublicKey) : varve_keys.Ext :=
  { standIn sk vk with
    hash_post := fun _ j _ => ok (.repeat _ j)
    hash_pad := fun _ _ j _ k n =>
      ok (tabled (fun a => if a + 1 = n.val ∧ k.val.headD 0#u8 ≠ j then 2#u16 else if j = 1#u8 then 1#u16 else 0#u16) n)
    hash_weigh := fun _ _ _ _ n => ok (tabled (fun a => if a = 0 then 1#u16 else 0#u16) n)
    ext_sign := fun k _ m _ => ok (some (copies (m.val.headD 0#u8) (match k.2 with | .MlDsa65 => 3309#usize | _ => 4627#usize)))
    ext_verify := fun _ _ m s => ok (decide (s.val.headD 0#u8 = m.val.headD 0#u8)) }

/-- No call of ML-DSA or ML-KEM fails. -/
structure Sure (H : Calls) (st : setup.Setup) (id : ℕ → setup.Identity) : Prop where
  decaps : ∀ d c k m, H.decaps d c = (H.encaps k m).2
  keys : ∀ π, ∃ a ∈ phaseKeys H st π, Log.SigningOk a.1
  signs : ∀ k, Log.SigningOk k → ∀ c m r, (H.sign k c m r).isSome
  lasting : ∀ a, Log.SigningOk (id a).signing

theorem Sure.reply {H st id} (h : Sure H st id) {k} (hk : Log.SigningOk k) (π m a y) :
    (reply H st π m (id a).signing k y).isSome := by
  rw [Session.reply, Log.written, Option.isSome_map]
  refine h.signs _ ?_ _ _ _
  split_ifs
  · exact h.lasting a
  · exact hk
theorem Sure.lucky {H st id} (h : Sure H st id) (fresh) : Lucky H st id fresh :=
  ⟨fun _ _ _ _ _ => h.decaps .., fun _ _ => let ⟨a, ha, hk⟩ := h.keys _; ⟨a, ha, fun _ _ => h.reply hk ..⟩⟩

/-- For each size of committee and each plan, the strict stand-ins return, found a session, and fail no call. -/
theorem strict_in (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl) :
    ∃ sk vk, let X := strict sk vk
      @HashesReturn X ∧ @KemReturns X.toExt ∧ @SignReturns X.toExt ∧ @PartsApart X.toExt ∧
      ∃ caller ls st seed secret id, st.n.val = n ∧ @Founded X.toExt caller pl ls st seed secret id ∧
        Sure (@calls X).toSession st id := by
  obtain ⟨vk, sk, pk', sk', -, -, hvk, hsk⟩ := Mldsa.Witness.keys_exist .MlDsa65
  letI X := strict sk vk
  have fill : Fills fun n => ok (zeros .U16 n) := fun n _ => (spec_ok _).2 ⟨zeros_length _ _, fun x hx => by
    rw [zeros_val] at hx; rw [List.eq_of_mem_replicate hx]; decide⟩
  have mark : ∀ j, Fills fun n => ok (marked j n) := fun j n hn => by
    unfold marked
    split
    · exact (spec_ok _).2 ⟨by simp [ones_val], fun x hx => by
        rw [ones_val] at hx; rw [List.eq_of_mem_replicate hx]; decide⟩
    · exact fill n hn
  have tab : ∀ g : Usize → ℕ → U16, (∀ n a, (g n a).val < 3329) → Fills fun n => ok (tabled (g n) n) := fun g hg n _ =>
    (spec_ok _).2 ⟨by simp [tabled_val], fun x hx => by
      rw [tabled_val] at hx; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact hg n a⟩
  have t : ∀ {α : Type} {a : α}, Ends (ok a) := (spec_ok _).2 trivial
  have hh : HashesReturn := by
    constructor <;> intros <;> first | exact t | exact fill | exact mark _ | exact fill 256#usize (by decide) |
      exact tab _ fun _ _ => by split_ifs <;> decide
  have ha : PartsApart := fun e z a he h0 _ _ ea ez => by
    have one : ∀ (b : Slice U8) (c : U8), (if b.length = 0 then 0#u8 else 1#u8) = c → hash.part b = ok a →
        a = Array.repeat 48#usize c := fun b c ec eb =>
      post (x := hash.part b) (P := fun y => y = Array.repeat 48#usize c) ((spec_ok _).2 (congrArg _ ec)) eb
    exact absurd (congrArg (·.val.head?) ((one e _ (if_pos he) ea).symm.trans (one z _ (if_neg h0.ne') ez))) (by decide)
  have hk : KemReturns := ⟨fun _ => (spec_ok _).2 (congrArg ok (decide_eq_true (zeros_length _ 1568#usize))), fun _ => t,
    fun _ => (spec_ok _).2 of_decide_eq_true, fun _ _ => (spec_ok _).2 ⟨fun _ => rfl, by rintro _ ⟨⟩; exact zeros_length _ 1568#usize⟩,
    fun _ _ => (spec_ok _).2 fun _ _ => rfl⟩
  have key : ∀ {c : Prop} [Decidable c], ∀ k ∈ (if c then some vk else none), c ∧ Log.PublicOk k := fun k h => by
    split_ifs at h <;> cases h; exact ⟨‹_›, _, hvk⟩
  have good : ∀ (m : Slice U8) (N : Usize), 0 < N.val → (copies (m.val.headD 0#u8) N).length = N.val ∧
      (ok (decide ((copies (m.val.headD 0#u8) N).slice.val.headD 0#u8 = m.val.headD 0#u8)) : Result Bool) = ok true :=
    fun m N hN => ⟨by simp [copies_val], congrArg ok (decide_eq_true (by
      show (copies _ N).val.headD _ = _
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [copies_val, hk]; rfl))⟩
  have hs : SignReturns := ⟨fun _ => (spec_ok _).2 ?_, fun _ => (spec_ok _).2 ?_, fun _ => (spec_ok _).2 key,
    fun _ => (spec_ok _).2 key, fun k _ _ _ _ => (spec_ok _).2 ?_, fun _ _ _ _ _ => t⟩
  rotate_left
  · rintro _ ⟨⟩
    refine ⟨⟨_, hsk⟩, vk, congrArg ok (if_pos (zeros_length _ 1952#usize)), fun c m r s e => ?_⟩
    rw [post ((spec_ok (p := fun x => ∀ y ∈ x, y = copies (m.val.headD 0#u8) 3309#usize) _).2 (by rintro _ ⟨⟩; rfl)) e s rfl]
    exact good m 3309#usize (by decide)
  · rintro _ ⟨⟩
    refine ⟨⟨_, hsk⟩, vk, congrArg ok (if_pos (zeros_length _ 2592#usize)), fun c m r s e => ?_⟩
    rw [post ((spec_ok (p := fun x => ∀ y ∈ x, y = copies (m.val.headD 0#u8) 4627#usize) _).2 (by rintro _ ⟨⟩; rfl)) e s rfl]
    exact good m 4627#usize (by decide)
  · rintro _ ⟨⟩
    show (copies _ _).val.length < _
    rw [copies_val, List.length_replicate]
    split <;> decide
  have hH := calls_are hh hk hs
  have hL := laws hk hs
  obtain ⟨_ | ⟨i, l⟩, e, a1, a2⟩ := spec_imp_exists ((Setup.Proof.identities calls hH).1 (.repeat _ 0#u8) (.repeat _ 0#u8))
  · exact absurd (a1.2 (by simp only [calls, read_ok (show ext.lasting_pair _ = ok _ from rfl)]; rfl)) (by simp)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (a1.1 rfl)
  have o := a2 _ rfl z hz
  obtain ⟨v, hv, -⟩ := (correct hs).1 _ z hz
  let ls : Slice setup.Listing := .from (List.replicate n l) (by simp; scalar_tac)
  have el : ls.val = List.replicate n l := by simp [ls]
  obtain ⟨_ | st, e', b1, b2⟩ := spec_imp_exists (Setup.Proof.setups calls (.repeat _ 0#u8) pl ls hH hL)
  · refine absurd (b1.2 ⟨by simpa [el], by simpa [el], hp, fun x hx => ?_⟩) (by simp)
    rw [el, List.map_replicate] at hx
    rw [List.eq_of_mem_replicate hx, show Setup.listed l = _ from o.2.2.2]
    exact ⟨(hL.1.1 _).2, by rw [hv]; rfl⟩
  have hF : Founded (.repeat _ 0#u8) pl ls st (fun _ => .repeat _ 0#u8) (fun _ => .repeat _ 0#u8) fun _ => i :=
    ⟨e', fun a h1 h2 => ⟨l, by rw [el, List.getElem?_replicate, if_pos (by simp [el] at h2; omega)]; rfl, e⟩⟩
  have pair : ∀ s, calls.phasePair s = some ((sk, .MlDsa87), nats (zeros .U8 2592#usize).val) := fun s =>
    read_ok (show ext.phase_pair _ = ok _ from rfl) _ _
  refine ⟨sk, vk, hh, hk, hs, ha, _, ls, st, _, _, _, by simpa [el] using (b2 st rfl).2.1, hF, fun _ _ _ _ => ?_, fun p => ?_,
    fun k h c m r => ?_, fun _ => o.1 ▸ hL.2.2.2 _ z hz⟩
  · show calls.decaps _ _ = (calls.encaps _ _).2
    simp only [calls, read_ok (show ext.decapsulate _ _ = ok _ from rfl), read_ok (show ext.encapsulate _ _ = ok _ from rfl)]
    rfl
  · obtain ⟨w, hw⟩ : ∃ w, phaseKeys calls.toSession st p = some ((sk, .MlDsa87), w) := by
      unfold phaseKeys
      rw [show calls.toSession.phasePair _ = _ from pair _, show calls.toSession.phasePair _ = _ from pair _]
      by_cases c : st.plan.count.val = 0
      · exact ⟨_, if_pos c⟩
      · exact ⟨_, if_neg c⟩
    exact ⟨_, hw, _, hsk⟩
  · show (calls.sign k c m r).isSome
    simp only [calls, h, if_true, read_ok (show ext.sign k _ _ _ = ok _ from rfl)]; rfl

end Refine.Seed.Witness
