import MoulinMajority.Witness.OnBytes.Sec
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

theorem sec_ring_enc (k : Kit G) (rs : KemState G) (h : Party G) (hc : rs.2.length < k.m ∧ k.host h = h) :
    KemCall.answer (Q := Empty) (R := Nothing) k false (fun _ => true) (.enc h) rs =
      (fun c : Coins × Coins => let y := k.K.enc (k.K.gen (rs.1 h)).1 c.1
        (some (y.1, List.ofFn y.2), rs.1, rs.2 ++ [(h, (y.1, List.ofFn y.2))])) <$> sample (unif _) := by
  simp only [KemCall.answer]
  rw [if_pos hc]
  rfl
def ringed1 (k : Kit G) (rs : KemState G) (h : Party G) (c : Coins × Coins) : KemState G :=
  (rs.1, rs.2 ++ [(h, (k.K.enc (k.K.gen (rs.1 h)).1 c.1).1, List.ofFn (k.K.enc (k.K.gen (rs.1 h)).1 c.1).2)])

theorem sec_enc_inl (k : Kit G) (g : Tab k) (h : Party G) (hh : (SecretCall.enc (G := G) (.inl h)).kept = false) (m : (Mid G).σ)
    (lo : (Lows k).σ) (hp : lo.1.pos + 32 ≤ 2 ^ 25) (hc : lo.2.2.length < k.m ∧ k.host h = h) (c : Coins × Coins) :
    ((some ((encAt k lo.1 (lo.1.pk h)).1, lo.1.kems.length) : Option (Bytes × ℕ)),
      (m, (encked lo.1 (encAt k lo.1 (lo.1.pk h)), ringed1 k lo.2 h c))) ∈
      (fixed g (raise (handler k (.sec (.enc (.inl h)) hh) (m, lo)))).support := by
  rw [sec_handler, sec_lows]
  dsimp only [Safe.answer]
  rw [sec_next lo.1 32 hp]
  simp only [true_or, if_true]
  simp only [pure_bind, serve_bind_]
  erw [show ∀ rs, Prog.serve ((kemGame k).inner Fun.Ans)
      (Sum.elim (fun h => Safe.ringed (KemCall.enc h)) (fun _ => pure (some ([], []))) (Sum.inl h) : Sf G (Option (Bytes × Bytes))) rs =
      right (lower (KemCall.answer (Q := Empty) (R := Nothing) k false (fun _ => true) (.enc h) rs)) >>= fun r => Prog.ret r from
    fun _ => rfl]
  erw [sec_ring_enc k lo.2 h hc]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨c, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩
end MoulinMajority.ByteMove.Wit
