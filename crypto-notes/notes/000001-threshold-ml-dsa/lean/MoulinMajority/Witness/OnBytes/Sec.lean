import MoulinMajority.Witness.OnBytes.Low
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

theorem sec_handler (k : Kit G) (x : SecretCall G) (h : x.kept = false) (m : (Mid G).σ) (lo : (Lows k).σ) :
    handler k (.sec x h) (m, lo) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> (right ((Lows k).host x lo) >>= fun r => Prog.ret ((r.1, ((), m.2)), r.2)) := rfl

theorem sec_lows (k : Kit G) (x : SecretCall G) (lo : (Lows k).σ) :
    (Lows k).host x lo = (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((kemGame k).inner Fun.Ans) (lo.1.answer k true x) lo.2 := rfl

theorem sec_next (s : Safe G) (n : ℕ) (hp : s.pos + n ≤ 2 ^ 25) :
    s.next true n = pure (s.u.read s.pos n, { s with pos := s.pos + n }) := by
  simp only [Safe.next, if_true]
  rw [if_neg (by omega)]
  rfl

theorem sec_safe_nonce (k : Kit G) (s : Safe G) (hp : s.pos + 64 ≤ 2 ^ 25) :
    s.answer k true .nonce = pure (s.u.read s.pos 64, { s with pos := s.pos + 64 }) := sec_next s 64 hp

theorem sec_nonce (k : Kit G) (g : Tab k) (h : SecretCall.nonce.kept = false) (m : (Mid G).σ) (lo : (Lows k).σ)
    (hp : lo.1.pos + 64 ≤ 2 ^ 25) :
    ((lo.1.u.read lo.1.pos 64 : Bytes), (m, (({ lo.1 with pos := lo.1.pos + 64 } : Safe G), lo.2))) ∈
      (fixed g (raise (handler k (.sec .nonce h) (m, lo)))).support := by
  rw [sec_handler, sec_lows, sec_safe_nonce k lo.1 hp]
  exact (PMF.mem_support_pure_iff _ _).2 rfl

def sourced (s : Safe G) (u : Stream) : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := u, pos := 0 }

theorem sec_source (k : Kit G) (g : Tab k) (h : SecretCall.source.kept = false) (m : (Mid G).σ) (lo : (Lows k).σ)
    (v : Fin 64 → Fin 256) :
    ((() : Unit), (m, (sourced lo.1 (g (funAt k (.g (label "source") (encode [List.ofFn v, lo.1.hedge.1, le 8 lo.1.hedge.2])))), lo.2))) ∈
      (fixed g (raise (handler k (.sec .source h) (m, lo)))).support := by
  have e : fixed g (raise (handler k (.sec .source h) (m, lo))) = (unif (Fin 64 → Fin 256)).bind fun v =>
      PMF.pure (((() : Unit), (m, (sourced lo.1 (g (funAt k (.g (label "source") (encode [List.ofFn v, lo.1.hedge.1,
        le 8 lo.1.hedge.2])))), lo.2))) : Unit × (Mid G).σ × (Lows k).σ) := rfl
  rw [e]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨v, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩
def encAt (k : Kit G) (s : Safe G) (pk : Bytes) : Bytes × Coins := k.K.enc pk ((s.u.read s.pos 32).getD · 0)
def encked (s : Safe G) (e : Bytes × Coins) : Safe G := { s with pos := s.pos + 32, kems := s.kems ++ [List.ofFn e.2] }

theorem sec_safe_enc_inr (k : Kit G) (s : Safe G) (key : Bytes) (hp : s.pos + 32 ≤ 2 ^ 25) :
    s.answer k true (.enc (.inr key)) = pure (some ((encAt k s key).1, s.kems.length), encked s (encAt k s key)) := by
  simp only [Safe.answer]
  rw [sec_next s 32 hp]
  rfl

theorem sec_enc_inr (k : Kit G) (g : Tab k) (key : Bytes) (h : (SecretCall.enc (G := G) (.inr key)).kept = false) (m : (Mid G).σ)
    (lo : (Lows k).σ) (hp : lo.1.pos + 32 ≤ 2 ^ 25) :
    ((some ((encAt k lo.1 key).1, lo.1.kems.length) : Option (Bytes × ℕ)), (m, (encked lo.1 (encAt k lo.1 key), lo.2))) ∈
      (fixed g (raise (handler k (.sec (.enc (.inr key)) h) (m, lo)))).support := by
  rw [sec_handler, sec_lows, sec_safe_enc_inr k lo.1 key hp]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
end MoulinMajority.ByteMove.Wit
