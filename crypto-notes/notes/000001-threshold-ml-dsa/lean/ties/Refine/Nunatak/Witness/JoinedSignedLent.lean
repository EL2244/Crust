import Refine.Nunatak.Witness.JoinedSigned
import Refine.Nunatak.Witness.JoinedBoundTaken
/-!
# With a constant digest, a reply that was signed abroad passes

Party 1 is corrupt. The adversary holds back round 1 of party 0, has party 0's caller sign a reply for an import, and gives that
reply with its true signature to party 2. If the hash of the digest is constant, checked passes on it. The adversary makes
no signature of its own, and this win meets the term for a clash in Statement.JoinedSigned (Witness/JoinedSignedClash). The constant hashes meet the
premises (Witness/JoinedBoundTaken).
-/
noncomputable section
namespace Refine.Nunatak.Joined.Signed.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (Str32 PState third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme)
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Joined.Bound.Witness (Flat)
open Refine.Nunatak.Wire (world)

variable {B : Keygen.Hashes} {Γ : Scheme} (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- Bytes that start as the input of an import's digest. -/
def imported : Bytes := ascii "nunatak/keygen-run" ++ [0]
/-- In party 1's place: rounds 0 and 1 through holding, a reply of party 0 signed abroad, and round 2 of party 2 on that reply. -/
def lender : Stages B Γ where
  σ := Unit
  first := do
    call (R := Run.Reply) (.start ρ)
    let (last, _) ← (bears (fun r i x _ => call (R := Bound.Run.Reply) (.deliver 0 i x (some r)))
      (thinks cs fun z => call (R := Bound.Run.Reply) (.oracle z)) 1 ρ 2 0 (.init 1 ρ n) [[], [], []] []).serve holding []
    let σ ← call (R := Run.Reply) (.abroad 0 imported [])
    let _ ← call (R := Run.Reply) (.deliver 0 2 last (σ.map (lent B 0 imported [], ·)))
    pure (0, ())
  rest _ _ _ := pure ⟨.new U8, .new U8⟩
/-- **With a constant digest, checked passes on the reply that was signed abroad**, on each draw with a distinct and short list of
keys, and the game is won as often. -/
def Lent : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) (D : Whole.Outside) enc own J strong ρ n cs,
  Takes B → Correct B → Flat B → Sound Γ →
  let A : Adversary B Γ := fun _ => (own, lender ρ n cs)
  listed 1 enc own ≤ chance C D 1 enc J strong A ∧ ∀ T, Game.Points B T.1 →
    Leaves (fun r => Keyed r.2.1 → ∃ σ, r.2.2.forged = some (0, lent B 0 imported [], σ)) (game C D T 1 enc J strong A)

theorem imported_abroad (keys : Identity) : ¬ Home keys imported := by
  rintro ⟨ρ, h⟩
  unfold runInput imported at h
  rw [List.append_assoc, List.append_assoc, List.prefix_append_right_inj] at h
  have := (List.cons_prefix_cons.1 h).1
  revert this
  generalize ρ = σ
  revert σ
  unfold roleByte
  decide
variable {ρ n cs} {C : Linked.Outside B} {T : Game.Tables B × Whole.Tables} {keys : Identity}
theorem lent_first (W : Words64) (P : Game.Points B T.1) (t : Takes B) (k : Correct B) (Y : Keyed keys) (flat : Flat B)
    (ks : Party → Γ.PK × Γ.SK) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (S : Signs (ks 0)) :
    Leaves (fun r => ∃ σ, r.2.forged = some (0, lent B 0 imported [], σ))
      (((lender ρ n cs).first.serve (runs C T 1 (fun i => (ks i).1) keys fun _ _ => False) ⟨⟨[], false⟩, [], none⟩).via (signer ks)) := by
  obtain ⟨x₀, e, h₀⟩ := started W C.toOutside T.1 (Classical.arbitrary (Prf B)) 1 ρ P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  have h (f a) : Keygen.Witness.Reached C T.1 1 ρ keys f a n cs (fun _ => 0)
      ⟨⟨ρ, f, a, fun i => .live (x₀ f a i), fun _ _ => none⟩, fun _ => none⟩ := ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨_, by
    show _ = PState.init i ρ (update f 1 n i); rw [update_of_ne hi], fit_init .., _, rfl, h₀ f a i⟩,
    fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩
  unfold lender
  dsimp only
  rw [serve_seq, serve_call, via_bind]
  simp only [runs, Bound.runs, Keygen.Bound.host, e]
  intro f a
  show Leaves _ (Prog.via _ (Prog.serve _ (_ >>= _) _))
  rw [serve_seq, via_bind, serve_serve_pair, via_map, via_serve, bind_map_left]
  refine Code.leaves_bind (bears_leaves (Keygen.Witness.agrees k) (unrefused cs C.toOutside T.1 1 n P t f a) (held C T keys ks)
    (fun z => call (R := Bound.Run.Reply) (.oracle z)) (fun _ _ => rfl)
    (fun r i x _ => call (R := Bound.Run.Reply) (.deliver 0 i x (some r))) (Holding ρ n C T keys cs f a) 2 (by decide)
    (holding_send W P t k Y ks) 2 0 le_rfl (fun _ => 0) _ (.init 1 ρ n) ⟨rfl, _, fun _ => 0, rfl, rfl, rfl, h f a, rfl, nofun⟩ (fun _ _ => rfl)
    (by show _ = PState.init 1 ρ (update f 1 n 1); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩) ?_
  rintro ⟨last, d, s⟩ ⟨sg, ⟨fo, r, sg', er, e₂, -, rv, quiet, -⟩, at', la⟩
  have two : sg 2 = 2 := at' 2 (by decide)
  obtain rfl : last = _ := la (by decide)
  have long := rv.long (i := 2) (by decide) (e₂.trans two)
  have same : lent B 0 imported [] = headOf 0 (runDigest C T.1 1 ρ keys f a n cs) := by
    have : B.sha imported = runDigest C T.1 1 ρ keys f a n cs := by
      unfold runDigest runInput
      rw [List.append_assoc, List.append_assoc]
      exact flat _ _
    rw [lent, this, str64_read64' long, List.append_nil]
  obtain ⟨x, ph, xs, go⟩ := call_met Keygen.bound W P t (Keygen.Witness.agrees k) Y rv (i := 2) (by decide) (by omega)
  obtain ⟨o, v, eo, -, -⟩ := go (before C T.1 1 ρ keys f a n cs (0 + 2)) (headOf 0 (runDigest C T.1 1 ρ keys f a n cs))
    (fun _ => by rw [if_pos (e₂.trans two)]; rfl) fun _ => (shown_zero k).symm
  have ask : runs C T 1 (fun i => (ks i).1) keys (fun _ _ => False) (.abroad 0 imported []) s =
      (·, { s with abroad := imported :: s.abroad }) <$> sign 0 (lent B 0 imported []) :=
    if_neg (by rw [show s.forged = none from fo]; simp [imported_abroad])
  dsimp only
  rw [serve_seq, serve_call, ask, bind_map_left, via_bind, sign, via_call]
  refine Code.leaves_bind (S _) ?_
  rintro _ ⟨σ, rfl, ok⟩
  rw [same] at ok ⊢
  have d := runs_deliver (shut' := fun _ _ => False) (pk := fun i => (ks i).1) (k := 0) (s := { s with abroad := imported :: s.abroad })
    (m := some (headOf 0 (runDigest C T.1 1 ρ keys f a n cs), σ)) (y := some (headOf 0 (runDigest C T.1 1 ρ keys f a n cs))) fo
    (by rw [show s.w.runs = _ from er]; rfl) ph (by decide) (shown_short (Keygen.Witness.agrees k) Nat.one_lt_two (fun _ => long) 1)
    (by rw [taken_eq V, Option.bind_some, if_pos ⟨ok, by rw [Keygen.Witness.headOf_length, long]; decide⟩]) eo
  rw [serve_seq, serve_call]
  erw [d]
  rw [xs, e₂, two, if_neg (show ¬ (2 : ℕ) = 1 by decide), show s.w.runs = _ from er]
  exact ⟨_, if_pos ⟨rfl, rfl, (by simp [show r.sent 1 (third 2 1) = none from quiet] :
    (List.findIdx? (fun u => decide (u.sent 1 (third 2 1) = some (headOf 0 (runDigest C T.1 1 ρ keys f a n cs)))) [r]) = none)⟩⟩
theorem lentPasses : Lent := fun W B Γ C D enc own J strong ρ n cs t k flat ⟨V, G⟩ => by
  intro A
  have play (T) (P : Game.Points B T.1) (ks : Party → Γ.PK × Γ.SK) (S : Signs (ks 0)) :
      Leaves (fun r => r.2.1 = identity 1 (fun i => (ks i).1) enc own ∧
        (Keyed r.2.1 → ∃ σ, r.2.2.forged = some (0, lent B 0 imported [], σ)))
        ((onKeys C D T 1 (fun i => (ks i).1) enc J strong A).via (signer ks)) :=
    on_keys (fun no => ⟨rfl, fun y => absurd y no⟩) fun Y => Code.leaves_mono
      (play_keeps (I := fun s => ∃ σ, s.forged = some (0, lent B 0 imported [], σ)) (lent_first W P t k Y flat ks V S)
        fun _ m s h => Code.leaves_mono (forged_stays m (by obtain ⟨_, e⟩ := h; rw [e]; rfl)) fun _ e => e ▸ h) fun _ h => ⟨rfl, fun _ => h⟩
  exact ⟨le_above fun T P => (odds_and (keys_sign G)).trans (odds_le _ fun ks h => Code.leaves_mono (play T P ks (h.1 0)) fun r x => .inr (by
      obtain ⟨_, e⟩ := x.2 (x.1 ▸ h.2); rw [e]; rfl)),
    fun T P => Code.leaves_bind (keys_sign G) fun ks h => Code.leaves_mono (play T P ks (h 0)) fun _ => And.right⟩

end Refine.Nunatak.Joined.Signed.Witness
