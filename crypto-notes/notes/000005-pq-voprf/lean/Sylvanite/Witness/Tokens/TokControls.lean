import Sylvanite.Witness.Tokens.ServedToy
import Sylvanite.Witness.Tokens.HostedHideToy
import Sylvanite.Witness.TokDesk.Odds
import Sylvanite.Witness.TokDesk.RunsD
import Sylvanite.Witness.TokDesk.Defaults
import Sylvanite.Proof.Impl.Tokens.InForce
import Sylvanite.Proof.Impl.Tokens.EngineShape
/-! Controls for the counts of calls, for `InForce`, `Visit.shows` and `spread`, and for the number of visits after an exchange. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
set_option maxRecDepth 100000

namespace Sylvanite.Impl.Tok.Toy
open Sylvanite.Tok Sylvanite.Tok.Served Final Final.Model

/-- The moves of `served_issued` count as one key, sixteen evaluations and one test. -/
theorem served_counts (z hz) {M : Model Tok.Bytes (Bridge.RB Tok.Bytes Block)} : Final.Within (M := M) (G := Move) (RG := SQ.Ans Unit) (do
      let _ ← call (.srv (.key none)); let _ ← call (.restart 0 boot); let _ ← call (postS z hz)
      let _ ← call (.redeem (site 100#u64) field 1#u64 [] fun _ => .inr false))
    (·.shape.calls) (fun _ => []) ⟨0, 1, 0, 16, 0, 1, 0, 0, 0, 0, 0⟩ := by
  constructor <;> refine Comp.Cost.mono (.query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ 0 fun _ => .pure ..) ?_ <;> exact le_rfl

/-- By `InForce`, a token for another origin's challenge is refused. -/
theorem foreign_refused (h : InForce) {O} [H : Hashing O] (c : auth.Credential) (x)
    (d : bytesV c.token.digest.val = sha256 (Challenge.enc ⟨0x5303, [98], [], []⟩)) : origin.check (site 100#u64) c 1#u64 ≠ .ok (.Ok x) := fun e => by
  obtain ⟨b, b1, b2⟩ := WP.spec_imp_exists (origin_ok_spec (site 100#u64))
  obtain rfl := b2.2 (site_wf (by simp))
  obtain ⟨r, r1, r2⟩ := h O H _ c 1#u64 b1
  cases Result.ok_injective (r1.symm.trans e)
  obtain ⟨⟨-, -, -, -, -, -, -, back, -, z, -⟩, -⟩ := r2.1 x rfl
  rw [d, show challengeOf O (site 100#u64) (1#u64 : U64).val back = chal by simp [challengeOf, site, chal, bytesV]; rfl] at z
  exact absurd z (by decide +kernel)
end Sylvanite.Impl.Tok.Toy

namespace Sylvanite.Impl.Tok.Wh.Toy
open Sylvanite.Tok Final Final.Model Un.Toy

theorem hosted_counts (l) : Model.Hashes (scriptT l) 0 ∧ Calls (scriptT l) (·.1.steps) l.length ∧
    ((∀ q ∈ l, q.1.shows = 0) → Calls (scriptT l) (·.1.shows) 2) := by
  induction l with
  | nil => exact ⟨(Comp.Cost.ask _).map _, (Comp.Cost.ask _).map _, fun _ => (Comp.Cost.ask _).map _⟩
  | cons q l ih =>
    refine ⟨Comp.Cost.bind' (Comp.Cost.ask _) (fun _ => ih.1) le_rfl, Comp.Cost.bind' (Comp.Cost.ask _) (fun _ => ih.2.1) ?_,
      fun h => Comp.Cost.bind' (Comp.Cost.ask _) (fun _ => ih.2.2 fun q m => h q (.tail _ m)) (by simp [h q (.head _)])⟩
    have : q.1.steps ≤ 1 := by cases q.1 <;> simp [UQ.steps]
    simp; omega

theorem hidden_counts (l) : Calls (scriptH l) (·.1.steps) (l.length + 1) := by
  induction l with
  | nil => exact (Comp.Cost.ask _).map _
  | cons q l ih =>
    refine Comp.Cost.bind' (Comp.Cost.ask _) (fun _ => ih) ?_
    have : q.steps ≤ 1 := by cases q <;> simp [HQ.steps]
    simp; omega

/-- A challenge for the origin o is not answered at the site p. -/
theorem other_site : message.allows_origin (sl [111#8]) (sl [112#8]) = .ok false ∧ ¬ AllowsOrigin [111#8] [112#8] := by
  have n : ¬ AllowsOrigin [111#8] [112#8] := by unfold AllowsOrigin; decide +kernel
  obtain ⟨b, e, g⟩ := WP.spec_imp_exists (Cl.c_allows (sl [111#8]) (sl [112#8]) (by simp [sl]))
  rw [sl_val, sl_val] at g
  cases b
  exacts [⟨e, n⟩, absurd (g.1 rfl) n]
end Sylvanite.Impl.Tok.Wh.Toy

namespace Sylvanite.Tok.Visit
open Impl Impl.Tok
variable {T K St Sk' E' T' K' St' Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk' E')
  (J : sylvanite_core.scheme.Scheme T' K' St' Sk E) [sylvanite_core.Hasher] (z : Scene) (sk : Sk) (ek : E) (pk)

theorem run_false (n first r recs) : run I J z sk pk (fun _ _ _ => PMF.pure false) first n r recs = PMF.pure false := by
  induction n generalizing first r recs with
  | zero => rfl
  | succ n ih => simp only [run]; (repeat' split) <;> simp [ih]

/-- Visits fail if the origin's OPRF refuses every token. -/
theorem refusing_fails (h : ∀ a b c d, J.verify a b c d = .ok false) (n st first recs) :
    shows I J z sk ek pk (n + 1) st first recs = PMF.pure false := by
  have a (x) : accepts J z ek st x = none := by
    have : Shape.Post (serve.admit J z.site (one ek) x.deref z.now) fun r => ∀ c, r ≠ .Ok c := by
      unfold serve.admit
      simp only [h, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      repeat' first | (refine .ok ?_; rintro _ ⟨⟩; done) | refine .bind fun _ _ => ?_ | split | dsimp only | contradiction
    unfold accepts; split
    · rename_i e; exact absurd rfl (this _ (val_some e) _)
    · rfl
  have e : (fun (h : Option Cl.V) first recs => (h.bind (accepts J z ek st)).elim (PMF.pure false) fun st => shows I J z sk ek pk n st first recs) =
      fun _ _ _ => PMF.pure false := by funext h _ _; cases h <;> simp [a]
  rw [shows, e, visit]
  split
  · cases val (auth.write_offer _) <;> simp [run_false]
  · rfl
end Sylvanite.Tok.Visit

namespace Sylvanite.Tok.Desk
open Final Final.Model Impl.Tok

/-- Clients whose counts take any value. -/
def wild {Q R} {M : Model Q R} {Λ} (c : accept.Config) : ∀ q : Query Λ, Unit → M.Adv Empty Empty.elim (q.Ans × Unit)
  | .look n, u => pure (some (c, { purse := fun _ _ => .ofNat _ n }), u)
  | .ask _, u => pure (((0, Λ.init), fun _ => none), u)
  | .setup .., u | .make .., u => pure (false, u)
  | .start .., u | .go .., u => pure (none, u)

/-- Three counts for one cell and one token a refill are too many classes. -/
theorem wild_spreads {Q R} {M : Model Q R} {Λ} (D P) : wrap (wild (M := M) (Λ := Λ) (usual 0x5303#u16 false))
    (spread D P kinds[0] (pure ([0, 1, 2], 5))) () = pure (true, ()) := by
  have b : batch kinds[0] (usual 0x5303#u16 false) ≤ 1 := by
    unfold batch Engine.completed Client.Config.count
    cases (val _).join <;> simp [Cl.cfgV, usual, Cl.Wit.cfg, show kinds[0].outputs = 1 from rfl]
  refine congrArg (fun x => Comp.pure (x, ())) (@decide_eq_true _ (_) ⟨_, [0, 1, 2].map fun n => { purse := fun _ _ => .ofNat _ n }, rfl, .inl ?_⟩)
  have : ([0, 1, 2].map fun n => Mem.now { purse := fun _ _ => .ofNat _ n } (5 : ℕ)).Nodup := by
    refine List.Nodup.of_map (· 0) ?_; simp only [List.map, Mem.now]; decide
  erw [List.map_map, List.toFinset_card_of_nodup this]
  rw [show (usual 0x5303#u16 false).cells.length = 1 from rfl]; simp; omega

namespace Weak
/-- Both visits that the exchange grants show a token. -/
def twoVisits := both ++ fills 0 1 (some 3) ++ [noon 1, .visits 0 1 2] ++ visit 0 3 111 ++ visit 0 4 111
theorem two_visits : ∀ b, holds (fun t => (steps t).count (some (.header [])) = 2) (swapped plain b twoVisits) = true := by decide +kernel
end Weak
end Sylvanite.Tok.Desk
