import Selection.Proof.Sdith.Eval
/-! Key generation. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure)
variable {P : Params}

theorem keyPair_ev (f : Fns P) (seed) {pos : Nat → Nat} (h : ∀ c, pos c < 185) :
    KeyPair f (ev (S := O P) f (keyPair seed pos)).1 (ev (S := O P) f (keyPair seed pos)).2 :=
  ⟨pos, h, (yields_iff (det_keyPair ..)).2 (by simp only [keyPair, ev_bind, ev_pure])⟩

theorem all_gen (f : Fns P) : All (fun k => KeyPair f k.1 k.2) (withFns f gen) := by
  simp only [gen, bind_eq, Ratio.withFns_bind, withFns_det (det_acceptedWords ..), withFns_det (det_keyPair ..),
    pure_bind']
  exact all_bind.2 (all_of_forall (fun seed => all_bind.2 (all_of_forall
    (fun _ => keyPair_ev f seed fun _ => Nat.mod_lt _ (by decide)) _)) _)

theorem genGivesKeyPairs : GenGivesKeyPairs := fun _ f _ _ h => Ratio.All.of_mass (all_gen f) h

def accepted (b : Block) : List Nat :=
  ((List.range 4).map fun t => (b.extractLsb' (32 * t) 32).toNat).filter (· < 185 * 23216039)

theorem acceptedWords_length (f : Fns P) (seed) (left found) :
    let g (s : Nat) : Block := f (.enc seed (.ofNat 128 (2 ^ 26 - 1 - s)))
    let n := (ev (S := O P) f (acceptedWords seed left found)).length
    56 ≤ n ∨ found.length + (List.range left).countP (fun s => accepted (g s) != []) ≤ n := by
  induction left generalizing found with
  | zero => exact .inr (Nat.le_refl _)
  | succ left ih =>
    intro g n
    simp only [n]
    rw [acceptedWords]
    split
    · exact .inl (by assumption)
    · rw [ev_bind]
      refine (ih (found ++ accepted (g left))).imp id fun h => Nat.le_trans ?_ h
      rw [List.range_succ, List.countP_append, List.length_append, List.countP_singleton]
      cases accepted (g left) <;> simp [g] <;> omega

def excess (b : Block) (t : Nat) : Fin 81 := Fin.ofNat 81 ((b.extractLsb' (32 * t) 32).toNat - 185 * 23216039)

theorem eq_of_words {b b' : Block} (h : ∀ t < 4, b.extractLsb' (32 * t) 32 = b'.extractLsb' (32 * t) 32) : b = b' := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := congrArg (·.getLsbD (i % 32)) (h (i / 32) (by omega))
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (show 0 < 32 by decide), Nat.div_add_mod] using this

theorem rejected_inj {b b' : Block} (hb : accepted b = []) (hb' : accepted b' = [])
    (h : ∀ t < 4, excess b t = excess b' t) : b = b' := by
  refine eq_of_words fun t ht => BitVec.eq_of_toNat_eq ?_
  have key (b : Block) (hb : accepted b = []) : ¬(b.extractLsb' (32 * t) 32).toNat < 185 * 23216039 := by
    have := List.filter_eq_nil_iff.1 hb _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    simpa only [decide_eq_true_eq] using this
  have h1 := key b hb
  have h2 := key b' hb'
  have h3 := congrArg Fin.val (h t ht)
  have h4 := (b.extractLsb' (32 * t) 32).isLt
  have h5 := (b'.extractLsb' (32 * t) 32).isLt
  simp only [excess, Fin.val_ofNat] at h3
  omega

theorem rejected_le {n : Nat} {g : Nat → Block} (hg : ∀ s < n, ∀ s' < n, g s = g s' → s = s') :
    (List.range n).countP (fun s => accepted (g s) == []) ≤ 81 ^ 4 := by
  rw [List.countP_eq_length_filter]
  have h := length_le_card (l := ((List.range n).filter fun s => accepted (g s) == []).map fun s =>
    (excess (g s) 0, excess (g s) 1, excess (g s) 2, excess (g s) 3)) <| by
    refine List.pairwise_map.2 ((List.nodup_range.filter _).imp_of_mem fun {a b} ha hb hne e => hne ?_)
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at ha hb
    simp only [Prod.mk.injEq] at e
    refine hg a ha.1 b hb.1 (rejected_inj ha.2 hb.2 fun t ht => ?_)
    match t, ht with
    | 0, _ => exact e.1
    | 1, _ => exact e.2.1
    | 2, _ => exact e.2.2.1
    | 3, _ => exact e.2.2.2
  simpa only [List.length_map, card_prod, card_fin] using h

theorem enoughWords : EnoughWords := by
  intro P H E seed hE
  refine ⟨_, (yields_iff (det_acceptedWords ..)).2 rfl, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ 26 := ⟨_, rfl⟩
  have h1 := acceptedWords_length ((cipherIn H).fns E) seed n []
  have h2 := rejected_le (n := n) (g := fun s => E.enc seed (.ofNat 128 (2 ^ 26 - 1 - s))) fun s hs s' hs' e => by
    have := congrArg (E.dec seed) e
    rw [(hE _ _).1, (hE _ _).1] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    omega
  have h3 := List.length_eq_countP_add_countP
    (fun s => accepted (E.enc seed (.ofNat 128 (2 ^ 26 - 1 - s))) == []) (l := List.range n)
  rw [← hn]
  refine h1.elim id fun h1 => Nat.le_trans ?_ h1
  rw [List.length_range] at h3
  simp only [Bool.not_eq_true, Bool.decide_eq_false] at h3
  show 56 ≤ 0 + (List.range n).countP fun s => !(accepted (E.enc seed (.ofNat 128 (2 ^ 26 - 1 - s))) == [])
  omega

end Selection.Sdith
