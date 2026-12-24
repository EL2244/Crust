import Sylvanite.Spec.Sponge.TracedClaims
import Sylvanite.Proof.Math.Sponge.Leak
import Sylvanite.Proof.Math.Leak.ExtraMain
/-! The claims with completed leakage, in the permutation model. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Cl
open Sylvanite.Comp hiding pure

section
variable {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)] {Γ : Play Rpm Leak} {Γ' : Play Rom Leak}
  {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {X : S.ClientSim} {L : S.Last}
  {Y : Simulator Rom Rom Leak} {C : Z.Setup} {red : Forgers Z Leak} {k : Numbers} {ps : Srv → ℕ}
  {c l : ℕ} (h : Carries Γ Γ' (Shake.sponge.emul l) (Shake.sponge.limited l) ps
    (Pw.price ps (2 ^ 57)) (2 ^ 57) slack)
include h

omit h in
theorem SecureAt.perm {S' : Scheme Bytes (Bridge.RB Bytes Block) Leak} {good}
    (h : Carries Γ (S'.play good Rom) (Shake.sponge.emul l) (Shake.sponge.limited l) ps
      (Pw.price ps (2 ^ 57)) (2 ^ 57) slack) (hp : ∀ q, ps q + S.nOut * 2 ^ 22 * q.wEval ≤ q.limited l)
    (hc : ∀ i t x y, ps (.check i t x y) ≤ 2 ^ 22) (H : SecureAt c (S'.play good Rom) S X L Y C k red)
    (hL : ∀ r, (L.name r).QBound 0 := by exact fun _ => .pure ..) :
    SecurePAt c l Γ S X L Y C k red := by
  have hp' : ∀ q, ps q ≤ q.limited l := fun q => (Nat.le_add_right ..).trans (hp q)
  have omu : ∀ {A n N}, AtServersP l A n N →
      Γ.servers (S.omu A) ≤ (S'.play good Rom).servers (S.omu (viaSim l A)) + slack (N + 2 ^ 22) :=
    fun a =>
    Emul.omu _ S _ ▸ (h.servers _ _ (cost_omu S hc (cost_weaker a.weight (by simpa using hp)))).1
  refine ⟨H.laws, fun A n N T a b c d e f => ?_, fun A n N T a b c => ?_, fun A n N T a b c => ?_,
    fun g p A n N T a b c => ?_, fun A n N T a b => ?_, fun A n N T a b => ?_,
    fun lim A n N T a b => ?_, fun A n N T a b => ?_⟩
  · exact (H.omu _ n T a.viaSim b c d e f).imp_left fun x => (omu a).trans (by gcongr)
  · refine (H.poprf _ n T a.viaSim b c).imp_left fun x => ?_
    rw [Emul.ideal]
    exact (h.servers A N (cost_weaker a.weight (by simpa using hp'))).gap_left.trans (by gcongr)
  · exact (H.omuAll _ n T a.viaSim b c).imp_left fun x => (omu a).trans (by gcongr)
  · refine (H.password g p _ n T a.viaSim b c).imp_left fun x =>
      (h.pw g p A N (cost_weaker a.weight fun q => ?_)).1.trans (by gcongr)
    cases q <;> simp [Pw.price, Pw.srvCalls, Pw.cliCalls, Srv.limited, Srv.keccaks, Srv.long]
    exact hp' _
  · have near := fun b => h.servers _ N ((cost_wrap (M := Rpm)
      (k := Scheme.trans b) (p' := ps)
      (fun q u => by
        rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [Scheme.trans]
        · exact (cost_call _ (by simpa [Pop1.calls] using hp' q)).map _
        · split
          · exact .pure ..
          · exact ((cost_call _ (hp' _)).bind fun _ => (cost_call _ (hp' _)).bind (m := 0)
              fun _ => .pure ..).mono (by simp [Pop1.calls, Srv.limited, Srv.keccaks, Srv.long])) a.weight ()).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.trans _ _)] at near
    exact ((near false).gap_both (near true)).trans
      (by gcongr; exact H.popriv1 _ n T a.viaSim b)
  · have near := fun b => h.clients ⊤ _ N ((cost_wrap (M := Rpm)
      (k := leftRight b) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | ⟨_, _, _, _, _⟩ | _ <;> simp only [leftRight, loadRef]
        · exact (cost_call _ le_rfl).map _
        · split
          exacts [.pure .., (cost_call _ le_rfl).map _]
        · exact (cost_call _ le_rfl).map _) a.clients []).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.leftRight _ _)] at near
    exact ((near false).gap_both (near true)).trans (by gcongr; exact H.priv _ n T a.viaSim b)
  · exact (h.clients lim A N a.clients).gap_left.trans (by gcongr; exact H.sim lim _ n T a.viaSim b)
  · exact (h.key A N a.clients).1.trans (by gcongr; exact H.key _ n T a.viaSim b)

theorem VerifiableAt.perm (H : VerifiableAt c Γ' S X k) : VerifiablePAt c l Γ S X k := by
  refine ⟨fun R A n N T a b => ?_, fun R A n N T a b => ?_, fun R A n N T a b => ?_,
    fun R A n N T a b => ?_, fun R m i j A n N T hi hj a b => ?_, fun R m D len A n N T d a b => ?_⟩
  · exact (h.verif R A N a.clients).1.trans (by gcongr; exact H.verif R _ n T a.viaSim b)
  · exact (h.uniq R A N a.clients).1.trans (by gcongr; exact H.uniq R _ n T a.viaSim b)
  · exact (h.clients R A N a.clients).gap_left.trans (by gcongr; exact H.exact R _ n T a.viaSim b)
  · have near := fun b => h.clients R _ N ((cost_wrap (M := Rpm)
      (k := pairs b) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | ⟨_, _, _, _, _⟩ | _ <;> simp only [pairs, loadRef]
        · exact ((cost_call _ (by simp [Pop2.calls])).map _).map _
        · split
          · exact .pure ..
          · exact ((cost_call _ le_rfl).bind fun _ => (cost_call _ le_rfl).bind (m := 0)
              fun _ => .pure ..).mono (by simp [Pop2.calls])
        · exact ((cost_call _ le_rfl).bind (m := 0) fun _ => .pure ..).mono (by simp [Pop2.calls])) a.weight ([], fun _ => none)).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.pairs _ _)] at near
    exact ((near false).gap_both (near true)).trans
      (by gcongr; exact H.popriv2 R _ n T a.viaSim b)
  · have near := fun b => h.clients R _ N ((cost_wrap (M := Rpm)
      (k := Scheme.batch m b) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | _ | _ | _ <;> simp only [Scheme.batch, loadRef]
        · exact ((cost_call _ (by simp [Batch.calls])).map _).map _
        · split
          exacts [.pure .., (cost_call _ (by simp [Batch.calls])).map _]
        · exact (cost_call _ (by simp [Batch.calls])).map _
        · exact .pure ..) a.weight {}).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.batch _ _ _)] at near
    exact ((near i).gap_both (near j)).trans
      (by gcongr; exact H.batch R m i j _ n T hi hj a.viaSim b)
  · have near := h.clients R _ N ((cost_wrap (M := Rpm)
      (k := Scheme.unlink D S.nOut m) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | _ | _ | _ | _ <;> simp only [Scheme.unlink, loadRef]
        · exact ((cost_call _ (by simp [Unlink.calls])).map _).map _
        · exact .sample _ _ _ fun _ => (cost_call _ (by simp [Unlink.calls])).map _
        · exact (cost_call _ (by simp [Unlink.calls])).map _
        · exact .pure ..
        · split
          exacts [.pure .., (Cost.coin _ _).map _]) a.weight {}).map
        fun o => decide (o.2.hidden = some o.1))
    refine near.1.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_)
      (H.unlink R m D len _ n T d a.viaSim b)) le_rfl)
    exact Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) A {}

end

section
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {S S' : Scheme Q R Leak} {H : ∀ q, R q}
  {E E' : View → Comp Q R (Leak → Leak')}

theorem Coupled.completed {α β} {r : α → β → Prop} {c : Comp Q R (Leak × α)} {c' : Comp Q R (Leak × β)}
    {v} {e : View → Leak → Leak'} (hE : ∀ v, Gives H (E v) (e v)) (hE' : ∀ v, Gives H (E' v) (e v))
    (h : Coupled (fun x y => x.1 = y.1 ∧ r x.2 y.2) (c.eval H) (c'.eval H)) :
    Coupled (fun x y => x.1 = y.1 ∧ r x.2 y.2) ((completed E v c).eval H) ((completed E' v c').eval H) := by
  rw [eval_completed hE, eval_completed hE']
  exact h.map _ _ fun _ _ x => ⟨congrArg _ x.1, x.2⟩

/-- Completing the leakage with programs that compute the same keeps a refinement. -/
def Scheme.Refines.addLeak (ρ : S.Refines S' H) {e : View → Leak → Leak'}
    (hE : ∀ v, Gives H (E v) (e v)) (hE' : ∀ v, Gives H (E' v) (e v)) :
    (S.addLeak E).Refines (S'.addLeak E') H where
  sk a b := ρ.sk a.1 b.1 ∧ a.2 = b.2
  ck := ρ.ck
  st a b := ρ.st a.1 b.1 ∧ a.2 = b.2
  consts := ρ.consts
  derive := ρ.derive
  keyGen s hs := by
    rw [eval_map, eval_map]
    refine (Coupled.completed hE hE' (ρ.keyGen s hs)).map _ _ ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨x, y⟩
    cases y with
    | some y => exact ⟨x, .some ⟨⟨y.1, y.2⟩, y.2⟩⟩
    | none => exact ⟨x, .none⟩
  names a b x := ρ.names _ _ x.1
  blindEval a b t r x := by
    simp only [eval_completed hE, eval_completed hE', ρ.blindEval _ _ t r x.1, x.2]
  evaluate a b t r x := by simp only [eval_completed hE, eval_completed hE', ρ.evaluate _ _ t r x.1]
  verify a b t r y x := by simp only [eval_completed hE, eval_completed hE', ρ.verify _ _ t r y x.1]
  upkeep a b x := by
    simp only [eval_completed hE, eval_completed hE', ρ.upkeep _ _ x.1, x.2, (ρ.names _ _ x.1).2]
  validate pk r := Coupled.completed hE hE' (ρ.validate pk r)
  shorten pk r l a h := by
    rw [eval_completed hE] at h
    obtain ⟨⟨l', o⟩, h', x⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain rfl : o = some a := congrArg Prod.snd x
    exact ρ.shorten pk r l' a h'
  stored sh r := Coupled.completed hE hE' (ρ.stored sh r)
  cref := ρ.cref
  blind a b t xs x := by
    rw [eval_map, eval_map]
    refine (Coupled.completed hE hE' (ρ.blind a b t xs x)).map _ _ ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨x, y⟩
    cases y with
    | some y => exact ⟨x, .some ⟨y.1, y.2, rfl⟩⟩
    | none => exact ⟨x, .none⟩
  finalize a b r x := by
    rw [eval_map, eval_map, ← x.2]
    refine (Coupled.completed (r := fun u v => u.1 = v.1 ∧ ρ.st u.2 v.2) hE hE' ?_).map _ _
      fun _ _ y => ⟨Prod.ext y.1 y.2.1, y.2.2, rfl⟩
    rw [eval_map, eval_map]
    exact (ρ.finalize _ _ r x.1).map _ _ fun _ _ y =>
      ⟨congrArg (·.1) y.1, congrArg (·.2) y.1, y.2⟩
  fn := ρ.fn

theorem Scheme.Prices.addLeak {v : Q → ℕ} {lab cKey cLoad cBlind cEval cFin cVal x}
    (h : S.Prices v lab cKey cLoad cBlind cEval cFin cVal) (hE : ∀ w, (E w).Cost v (x * w.weight)) :
    (S.addLeak E).Prices v lab (cKey + x * 8) (cLoad + x * 8) cBlind (cEval + x) cFin cVal :=
  have k : ∀ {α} w {c : Comp Q R (Leak × α)} {n m}, c.Cost v n → n + x * w.weight ≤ m →
      (completed E w c).Cost v m := fun w _ _ _ a b => (a.bind fun _ => (hE w).map _).mono b
  { derive := h.derive
    keyGen _ := (k _ (h.keyGen _) (by simp [View.weight])).map _
    upkeep _ := k _ (h.upkeep _) (by simp [View.weight])
    validate _ _ := k _ (h.validate ..) (by simp [View.weight])
    shorten _ := (h.shorten _).mono (Nat.le_add_right ..)
    stored _ _ := k _ (h.stored ..) (by simp [View.weight])
    blind _ _ _ := (k _ (h.blind ..) (by simp [View.weight])).map _
    blindEval _ _ _ := k _ (h.blindEval ..) (by simp [View.weight])
    finalize _ _ := (k _ ((h.finalize ..).map _) (by simp [View.weight])).map _
    evaluate _ _ _ := k _ (h.evaluate ..) (by simp [View.weight])
    verify _ _ _ _ := k _ (h.verify ..) (by simp [View.weight])
    fn _ _ _ _ := (h.fn ..).mono (by omega)
    few st r := Prices.leaves_bind 
      (P := fun o : _ × Option (List Bytes) × S.St => ∀ y, o.2.1 = some y → y.length ≤ S.nOut)
      (Prices.leaves_bind 
      (P := fun o : _ × Option (List Bytes) × S.St => ∀ y, o.2.1 = some y → y.length ≤ S.nOut)
        (Prices.leaves_bind (h.few st.1 r) fun _ e => e) fun _ e => Leaves.bind_all _ fun _ => e)
      fun _ e => e }
end

/-- `E` computes what a program computes that makes at most `2 ^ 20 v.weight` hash calls on strings below
`2 ^ 24` bytes. -/
def Brief {Leak Leak' : Type} (E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')) : Prop :=
  ∃ E₀ : View → Comp Bytes (RB Bytes Block) (Leak → Leak'),
    (∀ H, ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v) ∧ Gives H (E₀ v) (e v)) ∧
    ∀ v, (E₀ v).QBound (2 ^ 20 * v.weight) ∧ (E₀ v).Cost (wLong (2 ^ 24)) 0

noncomputable abbrev extraPrice (l : ℕ) : Srv → ℕ :=
  Srv.price (labelPrice l) (2 ^ 56 + 2 ^ 48) (2 ^ 45 + 2 ^ 48) (2 ^ 53) (2 ^ 38 + 2 ^ 45) (2 ^ 20) (2 ^ 22)

theorem extraPrice_le {l n} (hn : n ≤ 32) (q : Srv) :
    extraPrice l q + n * 2 ^ 22 * q.wEval ≤ q.limited l := by
  rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [extraPrice, Srv.price, Srv.limited, Srv.keccaks, Srv.long, Srv.wEval, labelPrice,
      Option.elim] <;> omega

theorem prices_extra {L L' : Type} {S : Scheme Bytes (RB Bytes Block) L} {X : S.ClientSim}
    (h : S.Costs X (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132) (s : ShortCalls S)
    (few : ∀ st r, Leaves (fun o => ∀ y, o.1.2 = some y → y.length ≤ S.nOut) (S.finalize st r))
    {E : View → Comp Bytes (RB Bytes Block) (L → L')}
    (hE : ∀ v, (E v).QBound (2 ^ 20 * v.weight) ∧ (E v).Cost (wLong (2 ^ 24)) 0) {l} (hl : 2 ^ 17 ≤ l) :
    ((S.trim num(digestBytes)).addLeak E).Prices (blocksOf l) (labelPrice l) (2 ^ 56 + 2 ^ 48) (2 ^ 45 + 2 ^ 48)
      (2 ^ 53) (2 ^ 38 + 2 ^ 45) (2 ^ 20) (2 ^ 22) := by
  have := prices_of h s few _root_.id (l := l) (by omega)
  rw [Scheme.mapLeak_id] at this
  refine this.addLeak (x := 2 ^ 45) fun v => (cost_blocks (hE v).1 (hE v).2 (b := 2 ^ 17)
    (by rw [if_neg (by omega)]; omega)).mono (by omega)

open Consts Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {Leak' : Type}

theorem carriesT (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)
    (z' : LazySizes C c k) (hn : P.nMain ≤ 32) (Good) {X}
    (hY : (lazy (bridge h (proofBytes h f)) (C.wire c k) (Leak.parties (shows _ c k) (C.wire c k))
      Good).Costs X (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132)
    {E : View → Comp Bytes (RB Bytes Block) (Leak.Shown → Leak')} (hE : Brief E)
    {l} (hl : 2 ^ 17 ≤ l) {T} (ρ : ∀ π : Equiv.Perm Shake.State, Nonempty ((T π).Refines
      ((scheme (C.wire c k) (Leak.parties (shows _ c k) (C.wire c k)) Good
        (bridge h (proofBytes h f))).addLeak E) (Shake.sponge.hash π))) :
    let good := fun pk r => (goodKey (C.wire c k) Good pk r).subst (bridge h (proofBytes h f)).lower
    Carries (Shake.sponge.play T good) (((scheme (C.wire c k) (Leak.parties (shows _ c k) (C.wire c k))
      Good (bridge h (proofBytes h f))).addLeak E).play good Rom) (Shake.sponge.emul l)
      (Shake.sponge.limited l) (extraPrice l) (Pw.price (extraPrice l) (2 ^ 57)) (2 ^ 57) slack := by
  intro good
  obtain ⟨E₀, he, hc₀⟩ := hE
  have hc := lazy_costs_le z' (h := h) (f := f) (C.wire c k) Good
  have hs := lazy_shortCalls (bridge h (proofBytes h f)) (C.wire c k) (attempts (C.wire c k)) Good
  rw [slack_eq]
  refine Shake.sponge.carries ρ (fun H => (he H).elim fun _ e =>
      ⟨((lazy_refinesL h f s z Good H).trim (n := num(digestBytes)) ?_).addLeak (fun v => (e v).2) fun v => (e v).1⟩)
    (fun H pk r => (lazy_goodKey h f s z H Good pk r).symm)
    (prices_extra hY (lazy_shortCalls ..) ?_ hc₀ hl) ?_ (fun _ => le_rfl) (by
      show _ + P.nMain * _ ≤ _
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _).trans (by norm_num))
  · intro m hm
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
    simp
  · rintro (_ | st) r
    · intro y e; cases e
    · simp only [lazy, typed, subst_map]
      refine Leaves.bind_all _ fun o y e => ?_
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact List.length_ofFn.le
  · intro pk r
    have := (cost_blocks (hc.validate pk none) (hs.validate pk none) (b := 2 ^ 15) (l := l)
      (by rw [if_neg (by omega)]; omega)).mono (m := 2 ^ 45 + 2 ^ 48) (by norm_num)
    simp only [lazy, typed, attempts, liftR, subst_map] at this
    simp only [goodKey, liftR, Comp.subst_bind]
    exact (cost_of_map (cost_of_map this)).bind (m := 0) fun o => by cases o <;> exact .pure ..

theorem Brief.completes {L L' : Type} {E : View → Comp Bytes (RB Bytes Block) (L → L')} {n}
    (h : Completes E n) (hn : n ≤ 2 ^ 20) (s : ∀ v, (E v).Cost (wLong (2 ^ 24)) 0) : Brief E :=
  ⟨E, fun H => (h.det H).imp fun _ e v => ⟨e v, e v⟩,
    fun v => ⟨(h.cost v).mono (Nat.mul_le_mul_right _ hn), s v⟩⟩

variable {D : Data C (proofs C.hashes c k)} [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  {E : View → Comp Bytes (RB Bytes Block) (Leak.Shown → Leak')} {x l : ℕ} {Γ : Play Rpm Leak'} {n : Numbers}
  (hE : Completes E x) (h : Carries Γ ((D.specL.addLeak E).play D.good Rom) (Shake.sponge.emul l)
    (Shake.sponge.limited l) (extraPrice l) (Pw.price (extraPrice l) (2 ^ 57)) (2 ^ 57) slack)
include hE h

theorem Data.SecureL.permT (H : D.SecureL (D.specL.play D.good Rom) n) (hn : P.nMain ≤ 32) :
    D.SecurePT E x l Γ n :=
  SecureAt.perm h (extraPrice_le hn) (fun _ _ _ _ => le_rfl) (Secure.addLeak hE H)
    fun _ => .pure ..

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
theorem Data.VerifiableL.permT (H : D.VerifiableL (D.specL.play D.good Rom) n) :
    D.VerifiablePT E x l Γ n := by
  exact VerifiableAt.perm h (Verifiable.addLeak hE H)

end Sylvanite.Final
