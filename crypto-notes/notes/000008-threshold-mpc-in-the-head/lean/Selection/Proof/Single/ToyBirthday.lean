import Selection.Proof.Single.ToyWins
/-! The birthday search wins when `ι` is the public part alone. -/
namespace Selection.Single
open Faest Scheme Toy
open Faest.Prog hiding pure bind

variable {lam h k d γ : Nat}
local notation "𝓢" => scheme lam h k d γ

theorem transfer_atMost (P : PreQ (𝓢) → Bool) (hP : ∀ j μ, P (.fin j μ) = false) (pub : GF lam) (μ μ' : Bits)
    (n : Nat) : (transfer pub μ μ' : Prog (𝓢).PreSig _).AtMost P n :=
  atMost_query.2 ⟨by simp [hP], fun | some _ => trivial | none => trivial⟩

theorem search_atMost (P : PreQ (𝓢) → Bool) (hP : ∀ j μ, P (.fin j μ) = false) (c : Bool)
    (hc : ∀ ι μ ctr, P (.fn (.last ι μ ctr)) = c) (pub : GF lam) (m : Nat) (seen : List (BitVec h × Bits)) :
    (search pub m seen : Prog (𝓢).PreSig _).AtMost P (if c then m else 0) := by
  induction m generalizing seen with
  | zero => exact transfer_atMost P hP ..
  | succ m ih =>
    refine atMost_query.2 ⟨fun e => by rw [hc] at e; simp [e], fun ch => ?_⟩
    dsimp only
    split
    · exact transfer_atMost P hP ..
    · exact (ih _).mono (by rw [hc]; cases c <;> simp)

theorem birthday_bounded (m : Nat) :
    (𝓢).Bounded (birthday m) m 1 ∧ (birthday m () : Prog (𝓢).PreSig _).AtMost PreQ.isOther 0 :=
  ⟨fun _ => ⟨fun pub => search_atMost PreQ.isHash (fun _ _ => rfl) true (fun _ _ _ => rfl) pub m [],
      Nat.le_refl _, fun pub => search_atMost PreQ.isPre (fun _ _ => rfl) false (fun _ _ _ => rfl) pub m []⟩,
    fun pub => search_atMost PreQ.isOther (fun _ _ => rfl) false (fun _ _ _ => rfl) pub m []⟩

theorem chainWith_nil (hv : if d = 0 then k = 0 else γ = 0) (F : (𝓢).Functions) (pub : GF lam)
    (a : Vector (GF lam) k) : chainWith F pub (List.finRange d) (vecBits a) = [] := by
  have len (js : List (Fin d)) (v : Bits) :
      (chainWith F pub js v).length = if js = [] then v.length else γ := by
    induction js generalizing v with
    | nil => rfl
    | cons j js ih => simp [chainWith, ih, toBits]
  split at hv
  · subst d k
    have : a.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    simp [chainWith, vecBits, this]
  · next hd =>
    have : List.finRange d ≠ [] := fun e => hd (by simpa using congrArg List.length e)
    exact List.eq_nil_of_length_eq_zero (by rw [len, ite_eq_right this, hv])

/-- The rest of the game after the call of `Pre`. -/
def rest (w r pub : GF lam) (a : Vector (GF lam) k) (p : Prog (𝓢).PreSig (Bits × (𝓢).Signature)) :
    Prog (𝓢).All Bool :=
  (p.simulate ((𝓢).preOracles () #v[w]) { presigs := [(pub, a, #v[r, w])] }).bind fun x =>
    ((𝓢).check () x.1.1 x.1.2).bind fun ok => .pure (ok && !x.2.signed.contains x.1.1)

theorem rest_transfer (w r pub : GF lam) (a : Vector (GF lam) k) (μ μ' : Bits) :
    rest (h := h) (d := d) (γ := γ) w r pub a (transfer pub μ μ') =
      ((𝓢).challenge pub a μ).bind fun x => ((𝓢).check () μ' (pub, a, ((𝓢).phi x.2 #v[r, w]).headD 0)).bind fun ok =>
        .pure (ok && ![μ].contains μ') :=
  (bind_assoc' ..).trans (bind_assoc' ..)

theorem transfer_wins (hv : if d = 0 then k = 0 else γ = 0) (w r : GF lam) (E : GF lam → GF lam)
    (a : Vector (GF lam) k) {pub : GF lam} (hpub : pub = (world w E : (𝓢).Others) (.mk 0 r)) {μ μ' : Bits}
    (hμ : μ' ≠ μ) {ch : BitVec h} {c : Cache (𝓢)} (h₁ : c.last.lookup (toBits pub.val, μ, (0 : Fin 1)) = some ch)
    (h₂ : c.last.lookup (toBits pub.val, μ', (0 : Fin 1)) = some ch) :
    All (fun x => x.1 = true) (run (world w E) (rest w r pub a (transfer pub μ μ')) c) := by
  refine all_run (P := (· = true)) _ _ c fun F hF => ?_
  have e₁ : chWith F pub a μ = ch := by rw [chWith, chainWith_nil hv]; exact hF.2.2 _ _ _ _ h₁
  have e₂ : chWith F pub a μ' = ch := by rw [chWith, chainWith_nil hv]; exact hF.2.2 _ _ _ _ h₂
  rw [rest_transfer, fix_bind, fix_challenge, pure_bind', fix_bind, fix_check, e₁, e₂, phi_some, hF.1,
    List.headD_cons, world_mk, ← hpub]
  simp [fix_pure, hμ]

/-- The probability that `m` further uniform values differ from each other and from `s` earlier ones. -/
def apart (N : Nat) : Nat → Nat → Rat
  | 0, _ => 1
  | m + 1, s => (1 - s / N) * apart N m (s + 1)

theorem avg_mem {l : List (BitVec h)} (hl : l.Nodup) : (avg fun x => ind (x ∈ l)) = l.length / (2 ^ h : Nat) := by
  have (x : BitVec h) : ind (x ∈ l) = lsum l fun v => ind (x = v) := by
    rw [← lsum_ind_eq_of_nodup hl]; exact lsum_congr fun _ _ => ind_congr eq_comm
  simp only [this, avg_lsum, avg_ind_eq, lsum_const, card_bitVec]
  grind

theorem search_wins (hv : if d = 0 then k = 0 else γ = 0) (w r : GF lam) (E : GF lam → GF lam)
    (a : Vector (GF lam) k) {pub : GF lam} (hpub : pub = (world w E : (𝓢).Others) (.mk 0 r))
    (m : Nat) (seen : List (BitVec h × Bits)) (c : Cache (𝓢)) (hn : (seen.map (·.1)).Nodup)
    (hs : ∀ e ∈ seen, m ≤ e.2.length ∧ c.last.lookup (toBits pub.val, e.2, (0 : Fin 1)) = some e.1)
    (hc : ∀ μ : Bits, μ.length < m → c.last.lookup (toBits pub.val, μ, (0 : Fin 1)) = none) :
    1 - apart (2 ^ h) m seen.length ≤
      (run (world w E) (rest w r pub a (search pub m seen)) c).expect fun x => ind (x.1 = true) := by
  induction m generalizing seen c with
  | zero => exact Rat.le_trans (by simp [apart, Rat.sub_self]) (expect_nonneg _ fun _ => ind_nonneg _)
  | succ m ih =>
    have fresh := hc (List.replicate m true) (by simp)
    let c' (ch : BitVec h) : Cache (𝓢) :=
      { c with last := ((toBits pub.val, List.replicate m true, (0 : Fin 1)), ch) :: c.last }
    have step : run (world w E) (rest w r pub a (search pub (m + 1) seen)) c = (bits h).bind fun ch =>
        run (world w E) (rest w r pub a (match seen.lookup ch with
          | some μ' => transfer pub (List.replicate m true) μ'
          | none => search pub m ((ch, List.replicate m true) :: seen))) (c' ch) := by
      show (ev _ ((𝓢).lazy (.last (toBits pub.val) (List.replicate m true) (0 : Fin 1)) c)).bind _ = _
      simp only [Scheme.lazy, fresh]
      rfl
    rw [step, expect_bind, expect_bits]
    refine Rat.le_trans ?_ (avg_mono (f := fun ch => (1 - apart (2 ^ h) m (seen.length + 1)) +
      ind (ch ∈ seen.map (·.1)) * apart (2 ^ h) m (seen.length + 1)) fun ch => ?_)
    · rw [avg_add, avg_const, avg_mul_right, avg_mem hn, List.length_map, apart]
      grind
    · have old : ∀ e ∈ seen, (c' ch).last.lookup (toBits pub.val, e.2, (0 : Fin 1)) = some e.1 :=
        fun e he => lookup_cons_of fresh (hs e he).2
      cases hl : seen.lookup ch with
      | some μ' =>
        have hm : (ch, μ') ∈ seen := by
          obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hl
          simp [e]
        rw [ind_true (List.mem_map_of_mem hm)]
        refine le_expect_on (transfer_wins hv w r E a hpub (fun e => ?_) (List.lookup_cons_self ..) (old _ hm))
          fun x hx => by rw [ind_true hx]; grind
        have : m + 1 ≤ μ'.length := (hs _ hm).1
        rw [show μ' = List.replicate m true from e, List.length_replicate] at this; omega
      | none =>
        have hm : ch ∉ seen.map (·.1) := by
          intro hm
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
          simpa using List.lookup_eq_none_iff.1 hl e he
        rw [ind_false hm, Rat.zero_mul, Rat.add_zero]
        refine ih _ (c' ch) (List.nodup_cons.2 ⟨hm, hn⟩) (fun e he => ?_) fun μ hμ => ?_
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨by simp, List.lookup_cons_self ..⟩
          · exact ⟨Nat.le_of_succ_le (hs e he).1, old e he⟩
        · have : μ ≠ List.replicate m true := fun e => by simp [e] at hμ
          simp only [c', List.lookup_cons]
          rw [beq_false_of_ne (by simp [this])]
          exact hc μ (by omega)

theorem birthday_ge (hv : if d = 0 then k = 0 else γ = 0) (w : GF lam) (E : GF lam → GF lam) (m : Nat) :
    1 - apart (2 ^ h) m 0 ≤ (𝓢).probROM (world w E) ((𝓢).preGame (birthday m)) := by
  have : (𝓢).preGame (birthday m) = .query (.other .secret) fun (w : GF lam) =>
      ((𝓢).others ((element lam).bind fun r => (vec (element lam) k).bind fun a => .pure (r, a))).bind fun x =>
        .query (.other (.mk 0 x.1)) fun (pub : GF lam) => rest w x.1 pub x.2 (search pub m []) := by
    refine congrArg (Prog.query _) (funext fun w => ?_)
    show ((((𝓢).others ((𝓢).pre () #v[w])).bind _).bind _).bind _ = _
    rw [pre_eq]
    simp only [others, lift_bind, lift_vec, lift_element, lift_pure, bind_assoc', pure_bind']
    rfl
  rw [probROM_eq, this]
  show _ ≤ (run _ (Prog.bind _ _) _).expect _
  rw [run_bind, run_others, bind_assoc', expect_bind]
  exact le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun x _ =>
    search_wins hv w x.1 E x.2 rfl m [] {} List.nodup_nil nofun fun _ _ => rfl

theorem birthday_wins (k d γ : Nat) (hv : if d = 0 then k = 0 else γ = 0) (w : GF 128) (E : GF 128 → GF 128) :
    999 / 1000 ≤ (scheme 128 16 k d γ).probROM (world w E) ((scheme 128 16 k d γ).preGame (birthday 1024)) :=
  Rat.le_trans (by decide +kernel) (birthday_ge hv w E 1024)

end Selection.Single
