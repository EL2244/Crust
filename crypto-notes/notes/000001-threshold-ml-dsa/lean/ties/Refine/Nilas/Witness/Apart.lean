import Refine.Nilas.Witness.OwnSetProof
/-! # Both wins of the game with leaks, on identity keys that differ -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function MeasureTheory ShortLived.Witness
open Refine.Nilas.Code
set_option maxRecDepth 10000
theorem forged_apart {Y : Setting} {C : Outside Y} {g : Y.Table} {a : Rho × Mat} (hT : Y.T = 2) (hs : Y.set = 65 ∨ Y.set = 87) {x x' : Party} (hz : x.key.length = if Y.set = 65 then 1952 else 2592)
    (hz' : x'.key.length = if Y.set = 65 then 1952 else 2592) (ne : x.key ≠ x'.key)
    (ht : Takes C g a) {v₁ v₂ : Bytes} (hv : ∀ e ∈ [(x.key, v₁), (x'.key, v₂)], e.2.length = sigLen Y.set ∧ (C.O g a).verify Y.set e.1
      (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨seen C g a (.list ⟨2, 2, 0, [x.key, x'.key]⟩), [1, 2], PK.of a 0,
        ⟨0, 0, []⟩⟩)) e.2 = true) {t : Code.State} (h1 : t.parties = [x, x']) (h2 : 0 ∉ t.corrupt) (h3 : t.log = []) :
    (∃ v, @verdict (C.X (C.O g a)) (claim₂ Y a x.key x'.key v₁ v₂ (forged g a)) = some (some v)) ∧
      @wins Y (C.X (C.O g a)) (claim₂ Y a x.key x'.key v₁ v₂ (forged g a)) t := by
  let _ : nilas.Ext := C.X (C.O g a)
  have hX := (C.runs g a).1
  have big := Witness.max_ge
  obtain ⟨⟨wf, nd⟩, eL⟩ := two_keys hs hz hz' ne
  rw [eL] at nd
  have sl : sigLen Y.set ≤ 4627 := by unfold sigLen; split <;> omega
  have l₁ : v₁.length = _ := (hv _ (.head _)).1
  have l₂ : v₂.length = _ := (hv _ (.tail _ (.head _))).1
  have len : (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++ (terms Witness.plainTerms).bytes ++
      [v₁, v₂].flatten).length ≤ 2 ^ 30 := by
    simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len, Witness.plain_bytes, List.length_replicate,
      List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil, l₁, l₂]; omega
  obtain ⟨rv, ev, hl⟩ := spec_imp_exists (holds_of_decode hX (slice (encodeList Y.set ⟨2, 2, 0, [x.key, x'.key]⟩)))
  rcases rv with v | _
  swap; · exact absurd wf hl
  have hl := hl.2
  rw [eL] at hl
  have eh : bytes v.hash.val = List.ofFn (seen C g a (.list ⟨2, 2, 0, [x.key, x'.key]⟩)) := by
    rw [← ofFn_fixed64, hl.2.2.2.2.2.2.2.2]
    exact ((ofFn_fix_le 64 _ (by simp [first])).trans (List.take_of_length_le (by simp [first]))).symm
  obtain ⟨k, ek, k2, k3, k4⟩ := Signs.check_takes hX hl nd (S := [1, 2]) (vs := [v₁, v₂]) (Code.bytes_slice len) rfl ⟨by simp, by simp⟩
    (by rw [Witness.terms_plain]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩) (encode_len _) rfl
    (fun σ h => by rcases List.mem_pair.1 h with rfl | rfl <;> assumption)
    fun j p σ c1 c2 => by
      rw [eh, Witness.terms_plain]
      rcases j with _ | _ | j <;> simp at c1 c2 <;> subst c1 c2
      exacts [⟨x.key, rfl, (hv _ (.head _)).2⟩, ⟨x'.key, rfl, (hv _ (.tail _ (.head _))).2⟩]
  have s1 := (forged_sig (g := g) (a := a)).1
  rw [Witness.terms_plain] at k4
  rw [show [1, 2].length = 2 from rfl] at ek
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice []) (slice (Fips204.encodeSig (forged g a))) hX)
  obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k4).le, Nat.zero_le _⟩, by rw [← bytes_length, slice_nil]; simp, by
    rw [k3, slice_nil, Code.bytes_slice (s1.le.trans (by decide))]; exact ht⟩
  obtain ⟨st, est, -⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    have a1 := congrArg List.length k2
    have a2 := congrArg List.length k3
    have a3 := congrArg (·.free.length) k4
    simp only [nats_length, bytes_length, encode_len, terms, List.length_cons, List.length_nil] at a1 a2 a3
    simp only [deref_val]; omega))
  have e : verdict (claim₂ Y a x.key x'.key v₁ v₂ (forged g a)) = some (some ([1, 2], bytes st.val)) := by
    simp only [verdict, value_ok ev, value_ok ek, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb,
      value_ok est, Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, k2]
  refine ⟨⟨_, e⟩, .inr ⟨short_slice len, ?_⟩⟩
  rw [e]
  simp only [eL]
  exact ⟨trivial, hT.symm, by simp, .inr (.inr ⟨1, by simp, 0, x, by rw [h1]; rfl, h2, rfl, by rw [h3]; simp⟩)⟩
end Refine.Nilas.Seeded
namespace Refine.Nilas.Code.Apart
open Common Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nilas Classical MeasureTheory ShortLived.Witness Function
set_option maxRecDepth 10000
def seededZero (s : Coins) : Bytes := (PK.of (s, 0) 0).encode
abbrev apartY (row : ShortLived.Row) : Setting := ⟨2, row, ownApart, .MlDsa65⟩
/-- The table, at a type that names no setting. -/
def bareTable {row : ShortLived.Row} (g : (apartY row).Table) : (x : Nilas.Point Bytes row.b) → x.Ans := g
def aCalls (row : ShortLived.Row) : Calls (apartY row) where
  toOutside := outsideWith _ (fun g a => { Own.answers row (bareTable g) a with keygen := fun _ s => some (seededZero s, []) })
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by
    have := Witness.max_ge
    refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩
    · obtain rfl := Option.some.inj h; simp only [seededZero, encode_len, List.length_nil]; omega
    · obtain rfl := Option.some.inj h; simp only [List.length_replicate]; omega
  mat a _ := a.2
  own _ := rfl
  keys _ s := ⟨fix 32 (seededZero s), _, rfl, fun _ _ => ⟨rfl, fun x hx => by
    obtain rfl := Option.some.inj hx; exact ⟨rfl, fun _ _ => rfl⟩⟩⟩
  vouch _ _ _ _ _ _ _ := rfl
  stock _ _ _ _ _ _ _ v := of_decide_eq_true v (.inr rfl)
  wider _ _ _ _ _ v := decide_eq_true fun _ => of_decide_eq_true v (.inl rfl)
def apartForger (row : ShortLived.Row) : Leaky.Adversary (apartY row) := fun i => do
  let z := i.2.getD 0 []; let z' := i.2.getD 1 []
  let L : Nilas.Committee Bytes := ⟨2, 2, 0, [z, z']⟩
  let _ ← Leaky.act (.offer 1 (slice (encodeList 65 L)) 2#u8); let _ ← Leaky.leak 0
  let h ← Leaky.act (Y := apartY row) (.point (.list L))
  let m := Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨h, [1, 2], PK.of i.1 0, ⟨0, 0, []⟩⟩)
  let s₁ ← zeroSig (fun x => Leaky.act (Y := apartY row) (.point (.h x))) (fix 32 z, i.1.2) m
  let s₂ ← zeroSig (fun x => Leaky.act (Y := apartY row) (.point (.h x))) (fix 32 z', i.1.2) m
  let σ ← zeroSig (fun x => Leaky.act (Y := apartY row) (.point (.h x))) i.1 (Nilas.formatted [] [])
  pure (Seeded.claim₂ (apartY row) i.1 z z' (Fips204.encodeSig s₁) (Fips204.encodeSig s₂) σ)
theorem a_enrol {row} (g : (apartY row).Table) (a) (c : Coins × Dig) :
    ∃ id, @enrol ((aCalls row).X ((aCalls row).O g a)) .MlDsa65 c = some ⟨c.1, c.2, some id⟩ ∧ bytes id.public.val = seededZero c.1 := by
  obtain ⟨r, er, hr, -⟩ := spec_imp_exists (from_seed_spec ((aCalls row).runs g a).1 .MlDsa65 (arr 32#usize c.1))
  obtain ⟨i, rfl, hi⟩ := Option.map_eq_some_iff.1 hr
  refine ⟨i, congrArg (Option.map _) (value_ok er), (congrArg Prod.fst hi).trans ?_⟩
  exact congrArg seededZero (fixed_arr 32#usize _)
theorem fz (s : Coins) : fix 32 (seededZero s) = s := by
  rewrite [seededZero, PK.encode_form]; exact Witness.fix_append _ _
theorem any_matrix (s : Coins) (A : Mat) : (PK.of (s, A) 0).encode = seededZero s := by
  rewrite [seededZero, PK.encode_form, PK.encode_form]; rfl
theorem a_takes {row} (g : (apartY row).Table) (a : Rho × Mat) (s : ℕ) (ρ : Rho) (m : Bytes) :
    (Fips204.encodeSig (zeroAt (fun y => g (.h y)) (ρ, a.2) m)).length = 3309 ∧
    ((aCalls row).O g a).verify s (PK.of (ρ, a.2) 0).encode m (Fips204.encodeSig (zeroAt (fun y => g (.h y)) (ρ, a.2) m)) = true :=
  have same (pk m σ) : ((aCalls row).O g a).verify s pk m σ = ((Own.ownCalls row).O (bareTable g) a).verify s pk m σ :=
    .trans (b := (Own.answers row (bareTable g) a).verify s pk m σ) rfl rfl
  ⟨(Own.takes (s := s) row (bareTable g) a ρ m).1, (same _ _ _).trans (Own.takes row (bareTable g) a ρ m).2⟩
set_option maxHeartbeats 1600000 in
open Leaky in
theorem apart_run {row} (g : (apartY row).Table) (a) (ok : (apartY row).Ok) (c₀ c₁ : Coins × Dig) (ne : c₀.1 ≠ c₁.1) :
    let X := (aCalls row).X ((aCalls row).O g a)
    ∃ ps, [c₀, c₁].mapM (@enrol X .MlDsa65) = some ps ∧ (ps.map Party.key).Nodup ∧
      Ends (aCalls row).toOutside g a (apartForger row (a, ps.map Party.key))
      (⟨ps, [], fun _ => none, 0, [], false, []⟩, []) fun o s => (s.2 = [0] ∧ s.1.broke = false ∧ s.1.corrupt = []) ∧
        ∀ whole, (∃ v, @verdict X o = some (some v)) ∧ @wins (apartY row) X o (@tested X whole o s) := by
  intro X
  obtain ⟨i₀, e₀, k₀⟩ := a_enrol g a c₀
  obtain ⟨i₁, e₁, k₁⟩ := a_enrol g a c₁
  have kne : bytes i₀.public.val ≠ bytes i₁.public.val := by
    rw [k₀, k₁]; intro c; exact ne ((fz _).symm.trans ((congrArg (fix 32) c).trans (fz _)))
  have l₀ : (bytes i₀.public.val).length = if 65 = 65 then 1952 else 2592 := by rw [k₀]; exact encode_len _
  have l₁ : (bytes i₁.public.val).length = if 65 = 65 then 1952 else 2592 := by rw [k₁]; exact encode_len _
  refine ⟨[⟨c₀.1, c₀.2, some i₀⟩, ⟨c₁.1, c₁.2, some i₁⟩], by simp only [X, List.mapM_cons, e₀, e₁]; rfl,
    by simpa [Party.key] using kne, ?_⟩
  obtain ⟨wf, eL⟩ := Seeded.two_keys (s := 65) (.inl rfl) l₀ l₁ kne
  refine ends_offer ok 1 2 rfl rfl List.not_mem_nil ⟨wf, congrArg Prod.snd eL, congrArg (·.1.t) eL, congrArg (·.1.key 2) eL⟩ rfl
    fun D _ r at₁ _ => ?_
  refine ends_leak (r := r) rfl (ends_seen (.list _) ⟨⟨le_rfl, le_rfl, (by decide : 2 ≤ 128), Nat.two_pow_pos 64, rfl⟩, fun k hk => by
    rcases List.mem_pair.1 hk with rfl | rfl
    exacts [l₀, l₁]⟩ ?_)
  iterate 3 refine ends_sig _ _ ?_
  refine ends_pure ⟨⟨rfl, rfl, rfl⟩, fun whole => ?_⟩
  have p1 : r.p = 1 := at₁.1
  have far {s : Leaky.State} (hs : ∀ ℓ ∈ s.2, ∀ u ∈ s.1.runs ℓ, u.p = 1) (hc : s.1.corrupt = []) (o) : 0 ∉ (@tested X whole o s).corrupt := by
    unfold tested
    split
    · simp only [touched, hc, List.append_nil, List.mem_filterMap, Option.map_eq_some_iff]
      rintro ⟨ℓ, m, u, hu, c⟩
      cases (hs ℓ m u hu).symm.trans c
    · split
      · simp only [exposed, hc, List.append_nil, List.mem_filterMap, Option.map_eq_some_iff, Option.filter_eq_some_iff]
        rintro ⟨ℓ, m, u, ⟨hu, -⟩, c⟩
        cases (hs ℓ m u hu).symm.trans c
      · rw [hc]; exact List.not_mem_nil
  have keep {s : Leaky.State} (o) : (@tested X whole o s).parties = s.1.parties ∧ (@tested X whole o s).log = s.1.log := by
    unfold tested; split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  refine Seeded.forged_apart (Y := apartY row) (C := (aCalls row).toOutside) (x := ⟨c₀.1, c₀.2, some i₀⟩) (x' := ⟨c₁.1, c₁.2, some i₁⟩)
    rfl (.inl rfl) l₀ l₁ kne (a_takes g a 0 a.1 _).2 (fun e he => ?_) (by rw [(keep _).1])
    (far (fun ℓ m u hu => ?_) rfl _) (by rw [(keep _).2])
  · rcases List.mem_pair.1 he with rfl | rfl
    · have := a_takes g a 65 (fix 32 (bytes i₀.public.val))
      refine ⟨(this _).1, ?_⟩
      have t := fun m => (this m).2
      have q : (PK.of (fix 32 (bytes i₀.public.val), a.2) 0).encode = bytes i₀.public.val := by rw [k₀, fz, any_matrix]
      rw [q] at t
      exact t _
    · have := a_takes g a 65 (fix 32 (bytes i₁.public.val))
      refine ⟨(this _).1, ?_⟩
      have t := fun m => (this m).2
      have q : (PK.of (fix 32 (bytes i₁.public.val), a.2) 0).encode = bytes i₁.public.val := by rw [k₁, fz, any_matrix]
      rw [q] at t
      exact t _
  · obtain rfl := List.mem_singleton.1 m
    cases hu
    exact p1
end Refine.Nilas.Code.Apart
namespace Refine.Nilas.Code
theorem winsApart : WinsApart := fun row ok => by
  refine ⟨Apart.aCalls row, Apart.apartForger row, fun i => ⟨?_, ?_, ?_⟩, fun i => ?_, fun g a c₀ c₁ ne => Apart.apart_run g a ok c₀ c₁ ne⟩
  iterate 2 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · repeat first | exact le_rfl | intro _
  · repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
end Refine.Nilas.Code
