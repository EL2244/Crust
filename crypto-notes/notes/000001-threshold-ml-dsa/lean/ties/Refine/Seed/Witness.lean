import Refine.Seed.Witness.Bodies
import Refine.Seed.Witness.Run
import Refine.Seed.Proof.Setup

/-! # The premises can be met, and an honest run ends

bodies_meet joins the code as it runs to the premises on outside calls. honest_run says that a session of honest parties,
founded by Setup::new and Identity::new, ends with a certified table at each member, unless chance fails a call of ML-DSA or
ML-KEM. admitted founds a session on the code as it runs. stand_in_runs shows the premises of honest_run met together,
and the run, under stand-ins for the outside calls. That no call fails in some run of the code as it runs is not shown. -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof

/-- Setup::new made the setup from the listings, and Identity::new made each party's identity and listing. -/
def Founded [varve.Ext] (caller : Array U8 32#usize) (pl : setup.Plan) (ls : Slice setup.Listing) (st : setup.Setup)
    (seed : ℕ → Array U8 32#usize) (secret : ℕ → Array U8 64#usize) (id : ℕ → setup.Identity) : Prop :=
  setup.Setup.new caller pl ls = ok (some st) ∧
    ∀ a, 1 ≤ a → a ≤ ls.length → ∃ l ∈ ls.val[a - 1]?, setup.Identity.new (seed a) (secret a) = ok (some (id a, l))
/-- The calls of this run that may fail by chance do not: ML-DSA makes the keys of each process and the 8n signatures,
and ML-KEM decapsulates each ciphertext from a dealer to another member to its key. -/
def Lucky (H : Calls) (st : setup.Setup) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize) : Prop :=
  Honest.Exact (plan H st st.n.val) (es H st id fresh) ∧ ∀ j ∈ party st, ∃ a ∈ phaseKeys H st (π H st id fresh j), ∀ k < 8,
    (reply H st (π H st id fresh j) (σ H st id fresh (k + 1) j) (id j.val).signing a.1 (y H st id fresh k j)).isSome

theorem idx_range {n a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ n) : (List.range' 1 n).idxOf? a = some (a - 1) :=
  List.idxOf?_eq_some_iff.2 ⟨by simp; omega, by simp; omega, fun j hj => by simp; omega⟩

/-- A founded session whose calls do not fail by chance is smooth. -/
theorem smooth [varve.Ext] {H : Setup.Calls} (hH : Setup.CallsAre H) (hL : Setup.Laws H) (hC : Correct H)
    (big : 2 ^ 63 ≤ Usize.max) {caller pl ls st seed secret id fresh} (hF : Founded caller pl ls st seed secret id)
    (hl : Lucky H.toSession st id fresh) : SetupOk st ∧ ∃ signer vk, Smooth H.toSession st id fresh signer vk := by
  obtain ⟨a1, a2⟩ := post (Setup.Proof.setups H caller pl ls hH hL) hF.1
  have ad := a1.1 rfl
  have md := a2 st rfl
  have hs := (Setup.Proof.in_range H _ pl _ st hL ad md).1
  have hn : st.n.val = ls.val.length := by simpa using md.2.1
  have own : ∀ j ∈ party st, ∃ l ∈ ls.val[j.val - 1]?, ∃ z ∈ H.lastingPair (key (seed j.val)),
      Setup.Owns H (secret j.val) z (id j.val, l) := fun j hj => by
    obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 hj
    obtain ⟨l, e1, e2⟩ := hF.2 j.val j1 (j2.trans hn.le)
    obtain ⟨b1, b2⟩ := post ((Setup.Proof.identities H hH).1 _ _) e2
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (b1.1 rfl)
    exact ⟨l, e1, z, hz, b2 _ rfl z hz⟩
  have : Nonempty (ext.SigningKey × List ℕ) := ⟨((id 0).signing, [])⟩
  choose! a ha using hl.2
  refine ⟨hs, fun j => (a j).1, fun j => (a j).2, hL.1, fun j hj => ?_, fun j hj => (ha j hj).1,
    fun j hj c m r s e => ?_, fun j hj => ?_, hl.1, fun k hk j hj => (ha j hj).2 k hk⟩
  · obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 hj
    obtain ⟨l, -, z, hz, o⟩ := own j hj
    exact Setup.Proof.readies H _ pl _ st _ _ z (id j.val, l) j.val _ big hL ad md hz o j1 (by rw [List.length_map]; omega)
  · obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 hj
    obtain ⟨l, el, z, hz, o⟩ := own j hj
    obtain ⟨v, hv, g⟩ := hC.1 _ z hz
    obtain ⟨g1, g2⟩ := g c m r s (o.1 ▸ e)
    have k := congrArg (·[j.val - 1]?) md.2.2.2.2.2.2.1
    simp only [List.getElem?_map, show ls.val[j.val - 1]? = some l from el, Option.map_some, o.2.2.2, show H.lastingKey z.2 = some v from hv,
      Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at k
    rw [Log.signedBy, md.2.2.2.2.2.1, List.length_map, idx_range j1 (hn ▸ j2), Option.bind_some, k]
    exact ⟨g1, g2⟩
  · obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 (ha j hj).1
    obtain ⟨v, hv, g⟩ := hC.2 _ b hb
    have l := hL.1.2.2.1 _ b hb
    split_ifs at e
    · rw [← Option.some.inj e, List.take_of_length_le l.le]; exact ⟨v, hv, g⟩
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 e
      rw [← e, List.take_left' l]; exact ⟨v, hv, g⟩

/-- With words of 64 bits, all n parties of a founded session join, deal, and go through the eight rounds of a run with
no complaint and no missing party. Each then finishes with a table under one root and a proof that certifies it. -/
theorem honest_run [varve.Ext] {H : Setup.Calls} (hH : Setup.CallsAre H) (hL : Setup.Laws H) (hC : Correct H)
    (big : 2 ^ 63 ≤ Usize.max) {caller pl ls st seed secret id fresh} (hF : Founded caller pl ls st seed secret id)
    (hl : Lucky H.toSession st id fresh) : ∃ r bs, Ran st id fresh 8 r bs ∧ Done st r bs :=
  let ⟨hs, _, _, h⟩ := smooth hH hL hC big hF hl
  runs hs h hH.1

/-- On the code as it runs, some seed gives a session's pair of keys, and for each size of committee and each plan in
range, Identity::new and Setup::new found a session. -/
theorem admitted (kem : varve_keys.Ext) (H : Setup.Calls) (hc : @Setup.CallsAre (running kem).toExt H) (hL : Setup.Laws H)
    (hk : Correct H) : (∃ s, (H.phasePair s).isSome) ∧ ∀ n, 4 ≤ n → n ≤ 128 → ∀ pl, PlanOk pl →
      ∃ caller ls st seed secret id, st.n.val = n ∧ @Founded (running kem).toExt caller pl ls st seed secret id := by
  letI X := (running kem).toExt
  obtain ⟨s', r', e1, hr'⟩ := (pair_some .MlDsa87).imp fun _ h => spec_imp_exists h
  refine ⟨⟨key s', by rw [← post (CallsAre.phasePair_is hc.1 s') e1]; cases r'; cases hr'; rfl⟩, fun n n4 n128 pl hp => ?_⟩
  obtain ⟨seed, r, e0, hr⟩ := (pair_some .MlDsa65).imp fun _ h => spec_imp_exists h
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hr
  have hy : (a.1, nats a.2.val) ∈ H.lastingPair (key seed) := by rw [← post (hc.2.2.2.2.1 seed) e0]; rfl
  obtain ⟨_ | ⟨i, l⟩, e, a1, a2⟩ := spec_imp_exists ((Setup.Proof.identities H hc).1 seed (.repeat _ 0#u8))
  · exact absurd (a1.2 (by rw [hy]; rfl)) (by simp)
  have o := a2 _ rfl _ hy
  obtain ⟨v, hv, -⟩ := hk.1 _ _ hy
  let ls : Slice setup.Listing := .from (List.replicate n l) (by simp; scalar_tac)
  have el : ls.val = List.replicate n l := by simp [ls]
  obtain ⟨_ | st, e', b1, b2⟩ := spec_imp_exists (Setup.Proof.setups H (.repeat _ 0#u8) pl ls hc hL)
  · refine absurd (b1.2 ⟨by simpa [el], by simpa [el], hp, fun x hx => ?_⟩) (by simp)
    rw [el, List.map_replicate] at hx
    rw [List.eq_of_mem_replicate hx, show Setup.listed l = _ from o.2.2.2]
    exact ⟨(hL.1.1 _).2, by rw [hv]; rfl⟩
  exact ⟨_, ls, st, fun _ => seed, fun _ => .repeat _ 0#u8, fun _ => i, by simpa [el] using (b2 st rfl).2.1,
    e', fun a h1 h2 => ⟨l, by rw [el, List.getElem?_replicate, if_pos (by simp [el] at h2; omega)]; rfl, e⟩⟩

/-! ## Stand-ins -/

def zeros (ty : UScalarTy) (n : Usize) : alloc.vec.Vec (UScalar ty) := .from (List.replicate n.val ⟨0⟩) (by rw [List.length_replicate]; scalar_tac)
theorem zeros_val (ty n) : (zeros ty n).val = List.replicate n.val ⟨0⟩ := by simp [zeros]
theorem zeros_length (ty n) : (zeros ty n).val.length = n.val := by rw [zeros_val, List.length_replicate]
def ones (n : Usize) : alloc.vec.Vec U16 := .from (List.replicate n.val 1#u16) (by rw [List.length_replicate]; scalar_tac)
theorem ones_val (n) : (ones n).val = List.replicate n.val 1#u16 := by simp [ones]
/-- Ones for party 1, and zeros for the others. -/
def marked (j : U8) (n : Usize) : alloc.vec.Vec U16 := if j = 1#u8 then ones n else zeros _ n
abbrev zero (N : Usize) : Result (Array U8 N) := ok (.repeat N 0#u8)

/-- Party 1 draws ones and has pads of ones, and the others zeros. A short key repeats its party's number, a seed the
first byte that it hashes, and the digest of a part says whether the part is empty. All other hashes give zeros. The KEM
has one key, one ciphertext and one shared key. The signature scheme has the keys sk and vk, signs with zeros, and
accepts all. -/
abbrev standIn (sk : mldsa.sign.SigningKey) (vk : mldsa.verify.PublicKey) : varve_keys.Ext where
  hash_weigh _ _ _ _ n := ok (zeros _ n); hash_stream _ _ _ _ _ n := ok (zeros _ n); hash_draw_key _ _ _ _ _ := zero _
  hash_part b := ok (.repeat _ (if b.length = 0 then 0#u8 else 1#u8)); hash_counted _ _ := zero _; hash_run _ _ := zero _; hash_draw_wide _ _ _ _ _ := zero _
  hash_draw_values _ j _ _ _ n := ok (marked j n); hash_sid _ _ := zero _; hash_kem_seed _ := zero _; hash_own _ := zero _
  hash_process _ _ _ _ := zero _; hash_post _ _ _ := zero _; hash_listed _ _ := zero _; hash_key _ _ j _ _ := ok (.repeat _ j)
  hash_pad _ _ j _ _ n := ok (marked j n); hash_seed _ _ b := ok (.repeat _ (b.val.headD 0#u8))
  hash_capsules _ := zero _; hash_leaf _ _ _ := zero _
  hash_node _ _ := zero _; hash_root _ _ := zero _; hash_shown _ _ := zero _; hash_matrix_entry _ _ _ := ok (zeros _ 256#usize)
  hash_batch _ _ _ := zero _; hash_keys_root _ _ _ := zero _; hash_key_leaf _ _ _ := zero _; hash_go _ _ := zero _
  hash_read _ := zero _; hash_tag _ _ _ _ _ _ := zero _; hash_mask _ _ := zero _; hash_reject _ _ _ := zero _
  hash_key_hash _ := zero _
  ext_kem_key _ := ok (zeros _ 1568#usize); ext_kem_expanded _ := ok ⟨zeros _ 3168#usize⟩
  ext_kem_key_valid k := ok (decide (k.length = 1568))
  ext_encapsulate _ _ := ok (some (zeros _ 1568#usize, ⟨.repeat _ 0#u8⟩)); ext_decapsulate _ _ := ok (some ⟨.repeat _ 0#u8⟩)
  ext_lasting_pair _ := ok (some ((sk, .MlDsa65), zeros _ 1952#usize))
  ext_phase_pair _ := ok (some ((sk, .MlDsa87), zeros _ 2592#usize))
  ext_lasting_key k := ok (if k.length = 1952 then some vk else none)
  ext_phase_key k := ok (if k.length = 2592 then some vk else none)
  ext_sign k _ _ _ := ok (some (zeros _ (match k.2 with | .MlDsa65 => 3309#usize | _ => 4627#usize)))
  ext_verify _ _ _ _ := ok true

/-- For each size of committee and each plan, stand-ins return, found a session, and fail no call of its run. -/
theorem stand_in (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl) :
    ∃ sk vk, Log.SigningOk (sk, .MlDsa87) ∧ let X := standIn sk vk
      @HashesReturn X ∧ @KemReturns X.toExt ∧ @SignReturns X.toExt ∧ @PartsApart X.toExt ∧
      ∃ caller ls st seed secret id fresh, st.n.val = n ∧ @Founded X.toExt caller pl ls st seed secret id ∧
        Lucky (@calls X).toSession st id fresh := by
  obtain ⟨vk, sk, pk', sk', -, -, hvk, hsk⟩ := Mldsa.Witness.keys_exist .MlDsa65
  letI X := standIn sk vk
  have fill : Fills fun n => ok (zeros .U16 n) := fun n _ => (spec_ok _).2 ⟨zeros_length _ _, fun x hx => by
    rw [zeros_val] at hx; rw [List.eq_of_mem_replicate hx]; decide⟩
  have mark : ∀ j, Fills fun n => ok (marked j n) := fun j n hn => by
    unfold marked
    split
    · exact (spec_ok _).2 ⟨by simp [ones_val], fun x hx => by
        rw [ones_val] at hx; rw [List.eq_of_mem_replicate hx]; decide⟩
    · exact fill n hn
  have t : ∀ {α : Type} {a : α}, Ends (ok a) := (spec_ok _).2 trivial
  have hh : HashesReturn := by
    constructor <;> intros <;> first | exact t | exact fill | exact mark _ | exact fill 256#usize (by decide)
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
  have hs : SignReturns := ⟨fun _ => (spec_ok _).2 ?_, fun _ => (spec_ok _).2 ?_, fun _ => (spec_ok _).2 key,
    fun _ => (spec_ok _).2 key, fun k _ _ _ _ => (spec_ok _).2 ?_, fun _ _ _ _ _ => t⟩
  rotate_left
  · rintro _ ⟨⟩
    refine ⟨⟨_, hsk⟩, vk, congrArg ok (if_pos (zeros_length _ 1952#usize)), fun c m r s e => ⟨?_, rfl⟩⟩
    rw [post ((spec_ok (p := fun x => ∀ y ∈ x, y = zeros .U8 3309#usize) _).2 (by rintro _ ⟨⟩; rfl)) e s rfl]
    exact zeros_length _ 3309#usize
  · rintro _ ⟨⟩
    refine ⟨⟨_, hsk⟩, vk, congrArg ok (if_pos (zeros_length _ 2592#usize)), fun c m r s e => ⟨?_, rfl⟩⟩
    rw [post ((spec_ok (p := fun x => ∀ y ∈ x, y = zeros .U8 4627#usize) _).2 (by rintro _ ⟨⟩; rfl)) e s rfl]
    exact zeros_length _ 4627#usize
  · rintro _ ⟨⟩
    refine (zeros_length _ _).trans_lt ?_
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
  have sign : ∀ k, Log.SigningOk k → ∀ c m r, (calls.sign k c m r).isSome := fun k h c m r => by
    simp only [calls, h, if_true, read_ok (show ext.sign k _ _ _ = ok _ from rfl)]; rfl
  refine ⟨sk, vk, ⟨_, hsk⟩, hh, hk, hs, ha, _, ls, st, _, _, _, fun _ => .repeat _ 0#u8, by simpa [el] using (b2 st rfl).2.1, hF,
    fun a _ b _ _ => by
      show calls.decaps _ _ = (calls.encaps _ _).2
      simp only [calls, read_ok (show ext.decapsulate _ _ = ok _ from rfl), read_ok (show ext.encapsulate _ _ = ok _ from rfl)]
      rfl, fun j _ => by
      obtain ⟨w, hw⟩ : ∃ w, phaseKeys calls.toSession st (π calls.toSession st (fun _ => i) (fun _ => .repeat _ 0#u8) j) =
          some ((sk, .MlDsa87), w) := by
        unfold phaseKeys
        rw [show calls.toSession.phasePair _ = _ from pair _, show calls.toSession.phasePair _ = _ from pair _]
        by_cases c : st.plan.count.val = 0
        · exact ⟨_, if_pos c⟩
        · exact ⟨_, if_neg c⟩
      refine ⟨_, hw, fun k _ => ?_⟩
      rw [reply, Log.written, Option.isSome_map]
      refine sign _ ?_ _ _ _
      split_ifs
      · exact o.1 ▸ hL.2.2.2 _ z hz
      · exact ⟨_, hsk⟩⟩

/-- For each size of committee and each plan in range, under stand-ins that meet Premises, the premises of honest_run hold
together, and the session runs to its end. -/
theorem stand_in_runs (big : 2 ^ 63 ≤ Usize.max) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl) :
    ∃ X : varve_keys.Ext, @Premises X ∧ ∃ H, @Setup.CallsAre X.toExt H ∧ Setup.Laws H ∧ Correct H ∧
      ∃ caller ls st seed secret id fresh r bs, st.n.val = n ∧ @Founded X.toExt caller pl ls st seed secret id ∧
        Lucky H.toSession st id fresh ∧ @Ran X.toExt st id fresh 8 r bs ∧ @Done X.toExt st r bs := by
  obtain ⟨sk, vk, -, hh, hk, hs, ha, caller, ls, st, seed, secret, id, fresh, hn, hF, hl⟩ := stand_in n n4 n128 pl hp
  letI X := standIn sk vk
  obtain ⟨r, bs, h⟩ := honest_run (calls_are hh hk hs) (laws hk hs) (correct hs) big hF hl
  exact ⟨X, premises hh hk hs ha, calls, calls_are hh hk hs, laws hk hs, correct hs, caller, ls, st, seed, secret, id, fresh,
    r, bs, hn, hF, hl, h⟩

end Refine.Seed.Witness
