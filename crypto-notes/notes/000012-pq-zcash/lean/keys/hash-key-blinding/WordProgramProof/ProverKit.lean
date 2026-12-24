import WordProgramProof.PublicCalls
/-! The row profile's kit: the prover's masks and public calls. It meets DevFormat.Ok and its calls are bounded. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open FamilyFormats PT ReferenceVerifier ReferenceVerifier.GeneratorTree
open TowerProofs.KeccakPrograms (e lanes HI iop)
open LedgerRules.ChainCircuits (W4 encW tagCv)
attribute [local irreducible] instFintypeQ
variable {π : Par} {α β : Type} {s : Sh} {P : Prog}
/-- message, nonce, coin in turn; the lengths of the messages -/
inductive Shp : PT Q (Cell0 π) (Fin 7 → Q) → List ℕ → Prop
  | abort {l} : Shp .abort l
  | last {m q} : Shp (.send m (.ret q)) []
  | msg {m k l} : (∀ c, Shp (k c) l) → Shp (.send m (.send [] (.coin k))) (m.length :: l)
/-- symbols in each message -/
def Sh.sched (s : Sh) : List ℕ := (s.K0 + s.r) :: (.replicate 9 2 ++ (.replicate 6 2 ++ 2 :: (.replicate 7 2 ++ (.replicate 7 1 ++ (.replicate s.LR 2 ++ [3, s.K0])))))
theorem sched_le (o : s.ok P = true) : (∀ n ∈ s.sched, 0 < n ∧ n ≤ 128) ∧ s.sched.length = 33 + s.LR := by
  have := (Sh.el o).1; have : s.K0 = s.t + 1 + s.m := rfl
  simp only [Sh.sched, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate, List.length_cons, List.length_append, List.length_replicate, List.length_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
theorem Shp.ch {m L l} {f : Cell0 π → Option α} {k} (a : m.length = L) (h : ∀ c, Shp (k c) l) : Shp (.send m (chal f k)) (L :: l) := a ▸ .msg fun y => by cases f y; exacts [.abort, h _]
theorem Shp.test {c l} {k : PT Q (Cell0 π) _} (h : Shp k l) : Shp (check c k) l := by unfold PT.check; split; exacts [h, .abort]
theorem Shp.rP {L l st} {M : List Q → ℕ → Q} {f : Cell0 π → Option Q} {k} (h : ∀ a, Shp (k a) l) : ∀ n rs v, Shp ((rP f st (fun rs => vec L (M rs)) n rs v).bind k) (.replicate n L ++ l)
  | 0, _, _ => h _
  | n + 1, rs, _ => cast (congrArg (Shp _ <| · :: _) (by simp [vec] : (vec L (M rs)).length = L)) (.msg fun y => by beta_reduce; cases f y; exacts [.abort, Shp.rP h n _ _])
theorem gp_shp (x) (M : Ms (C0 π s x)) : ∃ p, (F0 π s P x).gp M = .coin p ∧ ∀ y, Shp (p y) s.sched := have v : ∀ {n f}, (vec (K := Q) n f).length = n := by simp [vec]
  ⟨_, rfl, fun _ => .ch v fun _ => .rP (fun _ => .rP (fun _ => .ch v fun _ => .rP (fun _ => .rP (fun _ => .rP (fun _ => .test (.ch v fun _ => .test (.ch v fun _ => .last))) ..) ..) ..) ..) ..⟩
theorem plO_only (kf : π.kf = false) {cid u h p L} (sh : Shp (π := π) p L) : ∀ H c, (∀ n ∈ L, 0 < n ∧ n ≤ 128) → H.length % 2 = 0 → Only (kind π · = 1) (plO (coR s cid u h) p H c) (L.length * (2 ^ (max s.gq (s.x + 3) + 7) + 15)) := by
  induction sh with
  | abort => exact fun _ _ _ _ => .ret
  | last => intro H c _ a; rw [plO, coR, if_neg (by simp), if_pos (by simp; omega)]; exact .ret
  | @msg m _ _ _ ih =>
    intro H c b a; have := b _ (.head _)
    rw [plO, coR, if_neg (by simp), if_pos (by simp; omega), OP.bind, plO, coR, if_neg (by simp), if_neg (by simp; omega), List.length_cons, Nat.succ_mul]
    refine ((absorb_only kf ..).mono (fun _ => id) (Nat.add_le_add (Nat.pow_le_pow_right two_pos ?_) ?_)).bind fun _ => ih _ _ _ (fun n m => b n (.tail _ m)) (by simp; omega)
    · unfold Sh.bits; split_ifs <;> omega
    · simp [NL.nblk, show s0.ML = 16 from rfl]; omega
def pubE (k : Rows.D) (r : Req W4) : List W := (encW r.s).l ++ (encW r.c).l ++ (encW (step r.c r.al (dW k))).l ++ (encW r.x).l
variable (π s P) in
/-- THE KIT: masks as the prover reads them, the public calls on cid; the request's extra word is rw -/
noncomputable def signerE (n : ℕ) (cid : Rows.D) : DevFormat π W4 := ⟨s, P, n, (s.X + s.NS - 1) / 8, decE π s P _, fun k r => coR s cid (pubE k r)⟩
/-- private calls, and all calls, of one run -/
def Sh.priv (s : Sh) : ℕ := (s.X + s.NS - 1) / 8 + 1 + s.t * 2 ^ s.d
def Sh.all (s : Sh) : ℕ := (33 + s.LR) * (2 ^ (max s.gq (s.x + 3) + 7) + 15) + (s.d / 2 * (s.t * 2 ^ s.d) + s.ncap + 132) + s.priv
variable {net chid n cid} (t : okZ s P net chid n = true)
include t
attribute [local irreducible] Sh.body exR Prog.ok Sh.ok Prog.check Prog.full ReferenceVerifier.GeneratorTree.Ok Fr.gp Fr.colH Fr.hon Fr.mask
theorem signerE_ok (kf : π.kf = false) : (signerE π s P n cid).Ok net chid s.priv := by
  have u := t; simp only [okZ, Bool.and_eq_true, decide_eq_true_eq] at u
  have b := (Sh.el u.1.1.1.2).1; have : s.NS ≤ 6 * 128 := Nat.mul_le_mul (by omega) (by unfold Sh.K0 at b; omega)
  exact ⟨t, ⟨show (s.X + s.NS - 1) / 8 < _ by unfold Sh.X Sh.Z; omega, le_rfl⟩, decE_unif (M := (s.X + s.NS - 1) / 8) (by omega) u.2.1.1 (by omega), fun _ _ => co_calls (s := s) kf (by omega) _ _⟩
theorem run_only (kf : π.kf = false) (a r k) : Only (fun _ => True) ((sgnE net chid fun _ : Unit => signerE π s P n cid).run a r k) s.all := by
  simp only [okZ, Bool.and_eq_true, decide_eq_true_eq] at t
  have b := (Sh.el t.1.1.1.2).1; obtain ⟨s1, s2⟩ := sched_le t.1.1.1.2
  have z : ∀ u h x M (c : Cell0 π), Only (fun _ => True) (plO (coR s cid u h) ((F0 π s P x).gp (C := C0 π s x) M) [] c) (s.sched.length * (2 ^ (max s.gq (s.x + 3) + 7) + 15)) := fun u h x M c => by
    obtain ⟨q, eq, sh⟩ := gp_shp (P := P) x M; rw [eq]; exact (plO_only kf (sh c) [] c s1 rfl).mono (fun _ _ => trivial) le_rfl
  refine ((Only.askL _ fun _ _ => trivial).bind fun g => (Only.askL _ fun _ _ => trivial).bind fun h => ((((co_nil (s := s) kf (by omega) _ _ _ default).mono (fun _ _ => trivial) le_rfl).bind (z _ _ _ _)).bind (m := 0) fun _ => .ret).bind (m := 0) fun _ => .ret).mono (fun _ => id) ?_
  rw [length_toList, length_toList]; erw [card_fin, card_fin]; simp only [s2, signerE, Sh.all, Sh.priv]; omega
/-- Cap holds for the attacker that asks one device for one row -/
theorem cap_one (kf : π.kf = false) (r) : (sgnE net chid fun _ : Unit => signerE π s P n cid).Cap (tkD net chid) (fun _ => .sign () r fun _ => .ret ()) 1 0 s.all :=
  fun _ => ⟨fun _ _ => by rw [Sgn.only, if_pos rfl]; exact .sign fun _ => .ret, fun _ => (zero_add s.all ▸ (run_only t kf ..).bind fun _ => .ret).len _⟩
#print axioms signerE_ok
#print axioms cap_one
end TowerProofs.SlotPrograms
