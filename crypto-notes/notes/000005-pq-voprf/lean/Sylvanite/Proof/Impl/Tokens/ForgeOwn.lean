import Sylvanite.Spec.Tokens.ForgeOwn
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Impl.Tokens.Forge
import Sylvanite.Proof.Math.Final.TransferRefine
/-! The forging game in which the origin hashes with the oracle's own function. -/
open Aeneas Aeneas.Std sylvanite_tokens ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
open Sylvanite.Comp hiding pure
open Final hiding Bytes
open Final.Model

section
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

theorem named_inv (K : Memory M) (hd : ∀ sk t x y, (S.verify sk t x y).Det) {k : Kind} (hk : k ∈ kinds) (home)
    (A : M.Adv NQ (NQ.Ans Leak) Unit) (m) :
    ∀ o ∈ ((wrap (namedServers S k home) A {}).run (bookH S M) ({}, {}, m)).support, Inv S K k home o.1.2 o.2 :=
  inv_end_of S K _ (fun q _ _ h => letI := Hashing.oracle q.1; post_servers S K hd hk home q.2 h) A m

theorem named_unforgeable (K : Memory M) (hd : ∀ sk t x y, (S.verify sk t x y).Det) {k : Kind} (hk : k ∈ kinds)
    (hn : k.outputs = S.nOut) (home) (A : M.Adv NQ (NQ.Ans Leak) Unit) :
    Pr (namedLedger S k home A) (fun s => s.panicked ∨ s.Over k) ≤ S.omuAdv (namedForger S k home A) := by
  have := le_omu S K (wrap (namedServers S k home) A {}) (fun o => o.2.panicked ∨ o.2.Over k) (fun _ => False)
    (·.2.forgery k.outputs) fun m o ho hw => ?_
  · simpa [namedLedger, namedForger, real_map, pr_map, pr_eq_zero] using this
  have inv := named_inv S K hd hk home A m o ho
  obtain ⟨a, b⟩ := inv.counted.oneMore S hn (hw.resolve_left (by simp [inv.calm]))
  refine .inr ⟨inv.synced.1 ▸ a, fun io hio => ?_⟩
  obtain ⟨r, r1, r2, r3, rfl⟩ := b io hio
  exact r2 ▸ r3 ▸ inv.synced.2 r r1

theorem named_spent_once (K : Memory M) (hd : ∀ sk t x y, (S.verify sk t x y).Det) {k : Kind} (hk : k ∈ kinds)
    (home) (A : M.Adv NQ (NQ.Ans Leak) Unit) :
    Pr (namedLedger S k home A) Ledger.Twice ≤ collAdv (S.real (namedCollider S k home A)) := by
  have := real_mono S (wrap (namedServers S k home) A {}) (E := fun o => o.2.Twice)
    (E' := fun o => Collides o.2.collision) fun m o ho => (named_inv S K hd hk home A m o ho).spends.once
  simpa only [namedLedger, collAdv, namedCollider, real_map, pr_map, Collides] using this

theorem named_hashes (k home) {A : M.Adv NQ (NQ.Ans Leak) Unit} {n} (h : Hashes A n) :
    Hashes (namedForger S k home A) n ∧ Hashes (namedCollider S k home A) n := by
  have := cost_wrap (k := namedServers S k home) (w' := fun _ => 0) (fun q s => letI := Hashing.oracle q.1
    (cost_servers S _ (a := 0) (b := 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) k home q.2 s).mono
      (by cases q.2 <;> exact le_rfl)) h {}
  exact ⟨this.map _, this.map _⟩

theorem named_calls (k home) {w : Srv → ℕ} {a b} (ha : ∀ i t x, w (.eval i t x) ≤ a)
    (hb : ∀ i t x y, w (.check i t x y) ≤ b) {A : M.Adv NQ (NQ.Ans Leak) Unit} {n}
    (h : Calls A (fun q => FQ.weight w a b q.2) n) :
    Calls (namedForger S k home A) w n ∧ Calls (namedCollider S k home A) w n := by
  have := cost_wrap (k := namedServers S k home)
    (fun q s => letI := Hashing.oracle q.1; cost_servers S _ ha hb k home q.2 s) h {}
  exact ⟨this.map _, this.map _⟩
end

theorem challengeV_inj : Function.Injective challengeV := by
  rintro ⟨k, a, b, c⟩ ⟨k', a', b', c'⟩ h
  simp only [challengeV, Challenge.mk.injEq, bytesV_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  congr 1
  · exact UScalar.eq_of_val_eq h1
  all_goals ext1; assumption

/-- A challenge depends on the hash function at one point. -/
theorem challenge_at_congr {O O' : Bytes → Block} (H : Hashing O) (H' : Hashing O') (o : origin.Origin) (now back : U64)
    (h : O (contextIn o now back.val) = O' (contextIn o now back.val)) :
    @origin.challenge_at H.toHasher o now back = @origin.challenge_at H'.toHasher o now back := by
  obtain ⟨⟨c, t⟩, e, a, b⟩ := WP.spec_imp_exists (@challenge_at_spec O H o now back)
  obtain ⟨⟨c', t'⟩, e', a', b'⟩ := WP.spec_imp_exists (@challenge_at_spec O' H' o now back)
  rw [e, e']
  obtain rfl : t = t' := UScalar.eq_of_val_eq (b.trans b'.symm)
  obtain rfl : c = c' := by
    refine challengeV_inj (a.trans (Eq.trans ?_ a'.symm))
    by_cases p : o.period.val = 0
    · simp [Origin.challengeAt, originV, p]
    · simp only [Origin.challengeAt, Origin.endAt, originV, p, if_false, keyed, hashFn]
      rw [show List.replicate 8 0 ++ bytesV o.secret.val ++ 2 :: _ = contextIn o now back.val from rfl, h]
  rfl

theorem servers_congr {Q R Leak} (S : Scheme Q R Leak) {M : Model Q R} {O O' : Bytes → Block} (H : Hashing O)
    (H' : Hashing O') (k home) (q : FQ) (h : ∀ o f now fs b, q = .redeem o f now fs b →
      O (contextIn o now 0) = O' (contextIn o now 0) ∧ O (contextIn o now 1) = O' (contextIn o now 1)) (s) :
    @tokenServers H.toHasher _ _ _ S M k home q s = @tokenServers H'.toHasher _ _ _ S M k home q s := by
  rcases q with q | _ | ⟨o, f, now, fs, b⟩ | _
  · cases q <;> rfl
  · rfl
  · have e0 := challenge_at_congr H H' o now 0#u64 (h _ _ _ _ _ rfl).1
    have e1 := challenge_at_congr H H' o now 1#u64 (h _ _ _ _ _ rfl).2
    have c : @claim H.toHasher o f now = @claim H'.toHasher o f now := by
      unfold claim origin.check origin.open_end; rw [e0, e1]
    have i : @inForce H.toHasher o now = @inForce H'.toHasher o now := by
      unfold inForce; simp only [List.filterMap_cons, List.filterMap_nil]; rw [e0, e1]
    simp only [tokenServers, c, i]
  · rfl

variable {Leak : Type} (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) {M : Model Bytes (Bridge.RB Bytes Block)}
  {𝒪 : Bytes → Block} [H : Hashing 𝒪]

theorem run_lookUp (hM : M.Fixed 𝒪) (k home) (q : FQ) (s t) :
    (wrap (namedServers S k home) (lookUp q ()) s).run (srvH S M) t =
      ((fun o => ((o.1, ()), o.2)) <$> tokenServers S k home q s).run (srvH S M) t := by
  have ask (x : Bytes) (s : Ledger) : (wrap (namedServers S k home) (askHash x) s).run (srvH S M) t =
      PMF.pure ((𝒪 x, s), t) := by
    rw [askHash, wrap_alone, run_map]
    change PMF.map _ (Comp.run (srvH S M) (Comp.ask (Sum.inl (Sum.inr x))) t) = _
    rw [run_ask]
    simp [srvH, hM x, PMF.pure_map]
  rcases q with q | _ | ⟨o, f, now, fs, b⟩ | _
  case redeem =>
    simp only [lookUp, wrap_bind, run_bind, ask, PMF.pure_bind, wrap_map, wrap_call, namedServers]
    rw [servers_congr S (Hashing.oracle _) H k home _ ?_]
    rintro _ _ _ _ _ ⟨⟩
    refine ⟨if_pos rfl, ?_⟩
    dsimp only
    split
    · rename_i e; rw [e]
    · rfl
  all_goals
    simp only [lookUp, wrap_map, wrap_call, namedServers]
    rw [servers_congr S (Hashing.oracle _) H k home _ (by simp)]

/-- With the model's function in the origin, the game is the one in which `naming A` names it. -/
theorem own_eq (hM : M.Fixed 𝒪) (k home) (A : M.Adv FQ (FQ.Ans Leak) Unit) :
    ledger S k home A = namedLedger S k home (naming A) := by
  have : ∀ s t, (wrap (namedServers S k home) (naming A) s).run (srvH S M) t =
      (wrap (tokenServers S k home) A s).run (srvH S M) t := by
    intro s t
    unfold naming
    induction A generalizing s t with
    | pure a => rfl
    | query q f ih =>
      rw [← ask_bind]
      simp only [wrap_map, run_map] at ih
      rcases q with q | q
      · rw [← alone_ask]
        simp only [wrap_bind, wrap_alone, wrap_map, run_map, run_bind, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
      · change (wrap _ (_ <$> wrap _ (call (RG := FQ.Ans Leak) q >>= f) ()) s).run _ t = (wrap _ (call (RG := FQ.Ans Leak) q >>= f) s).run _ t
        simp only [wrap_bind, wrap_call, wrap_map, run_map, run_bind, run_lookUp S hM, PMF.map_bind, PMF.bind_map,
          Function.comp_def, ih]
    | sample p f ih =>
      rw [← coin_bind]
      simp only [wrap_map, run_map] at ih
      simp only [wrap_bind, wrap_coin, wrap_map, run_map, run_bind, run_coin, PMF.map_bind, PMF.bind_map,
        Function.comp_def, ih]
  simp only [ledger, namedLedger, real_eq, run_map, this]

def FQ.wRedeem : FQ → ℕ | .redeem .. => 1 | _ => 0

omit H in
/-- Two more hash queries for each redemption. -/
theorem naming_hashes {A : M.Adv FQ (FQ.Ans Leak) Unit} {n m} (h : Hashes A n) (h' : Calls A FQ.wRedeem m) :
    Hashes (naming A) (n + 2 * m) := by
  refine (Hashes.wrap (fun q _ => ?_) h (h'.smul 2) ()).map _
  have a (x) : Hashes (askHash (M := M) (Leak := Leak) x) 1 := .hon (Cost.ask _)
  cases q
  case redeem => exact (a _).bind (m := 1) fun _ => (a _).bind (m := 0) fun _ => (Hashes.call _).map _
  all_goals exact (Hashes.call _).map _

omit H in
theorem naming_calls {A : M.Adv FQ (FQ.Ans Leak) Unit} {w n} (h : Calls A w n) :
    Calls (naming A) (fun q => w q.2) n := by
  refine (Calls.wrap (fun q _ => ?_) h ()).map _
  cases q
  case redeem =>
    refine Calls.mono (n := 0 + (0 + _)) ((Calls.alone _ _).bind fun _ => (Calls.alone _ _).bind fun _ => ?_)
      (le_of_eq ((zero_add _).trans (zero_add _)))
    exact (Calls.call _ _).map _
  all_goals exact (Calls.call _ _).map _

end Sylvanite.Impl.Tok
