import Sylvanite.Spec.Lemmas.Math.Passwords.Aided.Kit
import Sylvanite.Proof.Math.Passwords.Aided.Defs
import Sylvanite.Proof.Math.Passwords.InstAll
/-! From the games of the many to the ideal bounds of the games with one victim. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

variable {Leak G G' O α β : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}
  {hard : Stretch → Bytes → Bytes → Bytes} {S : Scheme Bytes H Leak} {ver : Bool}

theorem hybrid_up (X : Simulator M (World.rom Bytes H encD) Leak) (g : Game G RG α) (A) :
    hybrid hard S (upSimRom X) ver g A = hybrid hard S X ver g A := by
  rw [← hybrid_eq, ← hybrid_eq, ideal_upRom]

/-- A classical simulator whose step at a response is no dearer than at a hash query. -/
structure RomAid (hard) (Γ : Played M Leak) (S : Scheme Bytes H Leak) (a c : ℕ) (ver : Bool) (o : Oprf M Leak)
    (X : Simulator M (World.rom Bytes H encD) Leak) : Prop where
  sim : RomSimBy hard Γ S a c ver o X
  one : S.nOut = 1
  ha : 1 ≤ a
  hc : 1 ≤ c
  fin : ∀ j r t, (X.step (.inr (.finish j r)) t).Cost
    (Sum.elim (Sum.elim (World.rom Bytes H encD).M.cost fun _ => 1) fun _ => 1) (a - 1)

/-- No condition and no error. -/
noncomputable def Oprf.free (M : Model Bytes H) (Leak : Type) : Oprf M Leak := ⟨fun _ _ _ => True, fun _ _ _ _ _ => 0⟩

variable {Γ : Played M Leak} {a c : ℕ} {o : Oprf M Leak} {X : Simulator M (World.rom Bytes H encD) Leak}

/-- The games as the ideal world with the shadow plays them. All theorems on single games apply to it. -/
theorem RomAid.ideal (h : RomAid hard Γ S a c ver o X) (Z : Shadow hard S X ver) :
    RomSimBy hard (fun g => hybrid hard S Z.Y ver g) S a c ver (.free _ _) Z.Y :=
  ⟨Z.steps h.hc h.sim.1 h.fin h.ha, Z.values h.sim.2.1, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    rw [hybrid_up]; simp [adv]⟩

theorem RomAid.close (h : RomAid hard Γ S a c ver o X) {g : Game G RG α} {w b T A} (l : g.Linear)
    (C : Covered g w b.keys) (hA : o.Covers w b T A) : adv (Γ g A) (hybrid hard S X ver g A) ≤ o.at' w b T g A :=
  hybrid_up X g A ▸ h.sim.2.2 _ _ _ hA.2 hA.1.pos rfl rfl l trivial C hA.1

/-! ### Costs -/

section
variable {C : Cast G RG G' RG'} {soft : G' → Bool} {fee : G' → ℕ} {junk : G}

abbrev fitP {K St SK} (fit : ∀ a : Act G K St SK, a.Ans RG → Prop) :
    ∀ a : Act G K St SK ⊕ ℕ, SumR (Act.Ans RG) (fun _ => Unit) a → Prop
  | .inl a, r => fit a r
  | .inr _, _ => True

theorem paid_free {K St SK : Type} {v : Act G K St SK → ℕ} {fit : ∀ a : Act G K St SK, a.Ans RG → Prop} {q n}
    {P : RG' q × C.ω K St SK → Prop} {w : C.ω K St SK} (h : SP v fit P (C.step q w) n) :
    SP (Sum.elim v fun _ => 0) (fitP fit) P (C.paid soft fee q w) n := by
  unfold Cast.paid
  dsimp only
  split
  · refine (SP.sim (fun _ => True) (fun a k _ => ?_) h trivial).bind fun o e => (SP.ask _).bind
      (fun _ _ => SP.pure' e.1) (Nat.zero_le _)
    exact (SP.ask (w := Sum.elim v fun _ => 0) (.inl a)).map (fun _ e => ⟨e, trivial⟩) le_rfl
  · exact (SP.ask _).bind (fun _ _ => SP.subst (fun a => SP.ask (w := Sum.elim v fun _ => 0) (.inl a)) h) (Nat.zero_le _)

theorem paid_fee {K St SK : Type} {fit q} {w : C.ω K St SK}
    (h : SP Act.fins fit (fun _ => True) (C.step q w) (if soft q then fee q else 0)) :
    SP (Sum.elim Act.fins id) (fitP fit) (fun _ => True) (C.paid soft fee q w) (fee q) := by
  unfold Cast.paid
  dsimp only
  split <;> rename_i e
  · rw [if_pos e] at h
    suffices ∀ {γ} (c : Acts G RG K St SK γ) k n, SP Act.fins fit (fun _ => True) c n → k + n = fee q →
        SP (Sum.elim Act.fins id) (fitP fit) (fun _ => True)
          ((c.sim (fun a n => (·, n + a.fins) <$> Comp.ask (R := SumR (Act.Ans RG) fun _ : ℕ => Unit) (.inl a)) k) >>= fun o =>
            Comp.ask (R := SumR (Act.Ans RG) fun _ : ℕ => Unit) (.inr (fee q - o.2)) >>= fun _ => pure o.1) n from
      this _ 0 _ h (zero_add _)
    intro γ c
    induction c with
    | pure x => exact fun k n _ e => ⟨by simp; omega, fun _ _ => trivial⟩
    | query x κ ih => exact fun k n h e => ⟨h.1, fun r z => ih r _ _ (h.2 r z) (by have := h.1; show k + x.fins + (n - x.fins) = _; omega)⟩
    | sample p κ ih => exact fun k n h e b z => ih b _ _ (h b z) e
  · rw [if_neg e] at h
    exact (SP.ask _).bind (fun _ _ => (SP.subst (fun a => SP.ask (w := Sum.elim Act.fins id) (.inl a)) h).mono
      fun _ => id) le_rfl

/-- The general form: `v` weighs acts, `u` the queries of the adversary that results. -/
theorem helped_cost {u fit} {v : Act G ℕ Tagged ℕ ⊕ ℕ → ℕ} {y : (M.E ⊕ Bytes) ⊕ (G' ⊕ Unit) → ℕ}
    (I : C.ω ℕ Tagged ℕ → Prop) (init : I C.init)
    (step : ∀ q w, I w → SP v fit (fun o => I o.2) (C.paid soft fee q w) (y (.inr (.inl q))))
    (act : ∀ x, SP u (fun _ _ => True) (fit x) (Act.aid (M := M) (Leak := Leak) (RG := RG) hard junk x) (v x))
    (e₁ : ∀ e, u (.inl (.inl (.inl e))) ≤ y (.inl (.inl e))) (e₂ : ∀ q, u (.inl (.inr q)) ≤ y (.inl (.inr q)))
    (e₃ : u (.inl (.inl (.inr .peek))) = 0) {A : Adv M Leak G' RG' α} {n} (h : A.Cost y n) :
    (C.helped hard soft fee junk A).Cost u n := by
  refine SP.prune (P := fun _ => True) ((SP.sim (fit := fun _ _ => True) I ?_ (.of_cost h) init).map (fun _ _ => trivial) le_rfl)
  rintro ((e | q) | q | q) w hw
  · exact (SP.ask _).map (fun _ _ => ⟨trivial, hw⟩) (e₁ e)
  · exact (SP.ask _).map (fun _ _ => ⟨trivial, hw⟩) (e₂ q)
  · exact (SP.subst act (step q w hw)).mono fun _ e => ⟨trivial, e⟩
  · exact (SP.ask _).map (fun _ _ => ⟨trivial, hw⟩) (e₃ ▸ Nat.zero_le _)

theorem aid_calls {a : Price} {x : G → ℕ} (h : x junk ≤ a.block ∧ x junk ≤ a.load ∧ x junk ≤ a.start) (z) :
    SP (Sum.elim (fun _ => 0) (Sum.elim x fun _ => 0)) (fun _ _ => True) (fitP Act.fit z)
      (Act.aid (M := M) (Leak := Leak) (RG := RG) hard junk z) (Sum.elim (Act.weight a x) (fun _ => 0) z) := by
  rcases z with (q | (_ | n | _ | _ | _ | _ | _ | _ | _) | _) | n
  case rand => exact (SP.coin _).mono (fun _ e => length_bytes e) (Nat.zero_le _)
  case block => exact ⟨Nat.zero_le _, fun _ _ => ⟨h.1, fun _ _ => ⟨Nat.zero_le _, fun _ _ => trivial⟩⟩⟩
  case validate => exact ⟨Nat.zero_le _, fun _ _ => ⟨h.2.1, fun _ _ => ⟨Nat.zero_le _, fun _ _ => trivial⟩⟩⟩
  case blind => exact ⟨Nat.zero_le _, fun _ _ => ⟨h.2.2, fun _ _ => ⟨Nat.zero_le _, fun _ _ => trivial⟩⟩⟩
  all_goals simp [Act.aid, SP, Comp.ask, Comp.map_def, Act.weight, fitP, Act.fit, Call.fit]

theorem aid_hashes (z) : SP (Sum.elim (Sum.elim (aided M Leak).cost fun _ => 1) fun _ => 0) (fun _ _ => True)
    (fitP Act.tagged z) (Act.aid (M := M) (Leak := Leak) (RG := RG) hard junk z) (Sum.elim Act.fins id z) := by
  rcases z with (q | (_ | n | _ | _ | _ | _ | _ | _ | _) | _) | n
  case rand => exact (SP.coin _).mono (fun _ e => length_bytes e) (Nat.zero_le _)
  case block | validate => exact ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩⟩
  case blind =>
    refine ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => ⟨le_rfl, fun r _ => ?_⟩⟩⟩
    rcases r with ⟨_, _, _, _ | _ | _ | _⟩ <;> rintro _ ⟨⟩
    rfl
  all_goals simp [Act.aid, SP, Comp.ask, Comp.map_def, Act.fins, fitP, Act.tagged, Act.fit, Call.fit]

/-- Calls of the game; `a` pays for the load that each job needs. -/
theorem Cast.Costs.helped {a x y} (c : C.Costs a x y ℕ Tagged ℕ)
    (h : x junk ≤ a.block ∧ x junk ≤ a.load ∧ x junk ≤ a.start) {A : Adv M Leak G' RG' α} {n}
    (hA : Calls A (Sum.elim y fun _ => 0) n) : Calls (C.helped hard soft fee junk A) (Sum.elim x fun _ => 0) n :=
  helped_cost c.I c.init (fun q w i => paid_free (c.step q w i)) (aid_calls h) (fun _ => le_rfl) (fun _ => le_rfl) rfl hA

theorem Cast.Fair.helped {mild} (c : C.Fair soft fee mild) {A : Adv M Leak G' RG' α} {n k}
    (hA : Model.Hashes A n) (hF : Calls A (Sum.elim fee fun _ => 0) k) : Model.Hashes (C.helped hard soft fee junk A) (n + k) :=
  helped_cost (y := Sum.elim (Sum.elim M.cost fun _ => 1) (Sum.elim fee fun _ => 0)) c.I c.init
    (fun q w i => ((paid_fee (c.fins q w i)).and (paid_free (c.owns q w i))).mono (fun _ e => e.2) le_rfl) aid_hashes
    (fun _ => le_rfl) (fun _ => le_rfl) rfl ((Cost.add hA hF).mono_weight (by rintro (_ | _ | _) <;> simp))
end

/-! ### The suites -/

theorem RomSimBy.aid {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak)
    {Γ o} (h1 : (specOf T f).nOut = 1)
    (h : RomSimBy hard Γ (specOf T f) (2 ^ 31) (2 ^ 42) ver o ((lazySim T).mapLeak f)) :
    RomAid hard Γ (specOf T f) (2 ^ 31) (2 ^ 42) ver o ((lazySim T).mapLeak f) :=
  ⟨h, h1, by norm_num, by norm_num, fun j r t => ((steps_of s.setting (.inr (.finish j r)) t).map _).mono
    (by simp only [Sum.elim_inr, Uc.SimQ.cost]; norm_num)⟩

theorem RomSimBy.data {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak)
    {setup Γ o} (h1 : (specOf T f).nOut = 1)
    (h : RomSimBy hard Γ ((T.data setup).spec.mapLeak f) (2 ^ 31) (2 ^ 42) ver o ((T.data setup).ucSim.mapLeak f)) :
    RomAid hard Γ ((T.data setup).spec.mapLeak f) (2 ^ 31) (2 ^ 42) ver o ((T.data setup).ucSim.mapLeak f) :=
  RomSimBy.aid s f h1 h

end Sylvanite.Pw
