import Sylvanite.Witness.Passwords.ArgonWitness
/-! With Argon2id as a random oracle, a changed record still opens if the envelope's tag depends on its key alone. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Final Final.Model Harden
open Recover
variable [Channel]
variable {Leak : Type} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {f : Bytes → Block}
  {W : Works S.CK S.St S.SK} {kref : Bytes} {Mk : S.SK → Bytes → Prop}

theorem op_step' {α} {g : Game Op Op.Ans α} {q s t} {Φ : _ → _ → Prop}
    (hc : ∀ h, Ext t h → Always (Live { W with hard := h } kref Mk) (Φ h) (g.step q s)) :
    Runs g.stretched (Leaks S W kref Mk) (fun a u => ∀ h, Ext u.2 h → Ext t h ∧ Φ h (a, u.1)) (raid' q) (s, t) :=
  Runs.step (g := g.stretched) (q := .inl q) (Ψ := fun o => ∀ h, Ext o.2.2 h → Ext t h ∧ Φ h (o.1, o.2.1))
    (Always.bind (argon_always (P := fun h => Live { W with hard := h } kref Mk) (Φ := fun h o => Ext t h ∧ Φ h o)
      (fun h q r n e => by
        rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact e.1 | exact (n _ _ _ rfl).elim)
      (fun _ _ _ _ => rfl) _ t fun h e => (hc h e).mono fun _ x => ⟨e, x⟩) fun _ e => .pure _ e)

noncomputable def forger (D : PMF Bytes) : PlanA S Unit := do
  let _ ← raid' (.draw D)
  let _ ← raid' .key
  let _ ← raid' (.enrol cfg₀ [] zeros ones)
  let _ ← raid' (.deliver 0 net₀)
  let r ← raid' (.steal 0)
  let _ ← raid' (.verify cfg₀ [] (some (tamper (r.getD []))))
  let _ ← raid' (.deliver 1 net₀)
  pure ()

theorem stretched_forge (h : Lives S hard f W kref Mk) {p D} (hD : Dict 0 p D)
    (loose : ∀ k fs fs', hashF W.H num(digestBytes) "envelope tag" (k :: fs) = hashF W.H num(digestBytes) "envelope tag" (k :: fs')) :
    (forging (shOf W) rates₀ true 0 p).stretched.play S hard (Script.adv S hard (M := fixed (R := H) f) (forger D)) =
      PMF.pure true := by
  rw [play_from (s := (({} : Site S.CK S.St S.SK), [])) rfl]
  refine from_eq (leaks h) ?_
  refine (op_step (Φ := fun _ o => ∃ w, o.2 = ({ pw := some (D, w) } : Site S.CK S.St S.SK))
    fun _ => .sample _ _ fun w _ => .pure _ ⟨w, rfl⟩).bind ?_
  rintro _ ⟨s, t₀⟩ e
  obtain ⟨w, e⟩ := e _ (ext_fill _)
  cases e
  refine (op_step fun a => key_ok (W := { W with hard := a }) (b := false) rfl rfl).bind ?_
  rintro _ ⟨s, t₁⟩ e
  obtain ⟨sk, pk, ck, m, pr, e⟩ := e _ (ext_fill _)
  cases e
  refine (op_step fun a => enrol_ok (W := { W with hard := a }) (b := false) h.short rfl rfl rfl rfl).bind ?_
  rintro r ⟨s, t₂⟩ E
  obtain ⟨hd, L, l, ak, -, e⟩ := E _ (ext_fill t₂)
  cases e
  have ak : ∀ a, AskedL { W with hard := a } ck (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L := fun a =>
    ⟨fun b m => by obtain ⟨⟩ := ak.all b m; constructor <;> assumption, ak.len⟩
  let Ψ a (o : Site S.CK S.St S.SK) := ∃ nonce q c cl, nonce.length = 32 ∧ Harden.Small 2 q ∧ o = settled kref sk ck D w c q cl
    (asksOf kref (tagOf hd) L) hd (encloseF W.H (rwOf { W with hard := a } kref ck hd w) (ctx []) zeros nonce) zeros
  refine Runs.bind (op_step (q := .deliver 0 net₀) (Φ := fun a o => ∃ resp y, o.1 = Except.ok (resp, y) ∧ Ψ a o.2) fun a => ?_) ?_
  · dsimp only [forging, raid]
    refine deliver_ok (W := { W with hard := a }) (b := false) (Mk := Mk) (z := True) (sk := sk) h.short (fun _ _ => id)
      (m := 0) (by exact ⟨rfl, rfl, pr, small₀⟩) (by decide) l (ak a) (by rfl) (Ψ := fun o => Ψ a o.2) fun rs q c cl r sm => ?_
    refine Always.bind (enrolled_ok h.short pr rfl (ak _) r) ?_
    rintro _ ⟨_, rfl, nonce, ln, rfl⟩
    exact .pure _ ⟨nonce, q, c, cl, ln, sm, by simp [settled, Except.toOption, Except.isOk, Except.toBool, Web.blank, web₀]⟩
  rintro r ⟨s, t₃⟩ E
  obtain ⟨_, _, -, nonce, q, c, cl, ln, sm, e⟩ := E _ (ext_fill t₃)
  dsimp only at e
  subst e
  generalize he : encloseF W.H _ (ctx []) zeros nonce = env at E
  have le : env.length = num(64 + digestBytes) := he ▸ length_env rfl ln
  refine (Runs.step (Ψ := fun o : Option Bytes × Site S.CK S.St S.SK × ArgTable => o = (some (recOf kref hd env),
      robbed kref sk ck D w c q cl (asksOf kref (tagOf hd) L) hd env zeros, t₃)) (.pure _ (by rfl))).bind ?_
  rintro _ _ ⟨⟩
  set env' := (env.take 64).map (~~~ ·) ++ env.drop 64 with hE
  have le' : env'.length = num(64 + digestBytes) := by simp [hE, le]
  have et : tamper (recOf kref hd env) = recOf kref hd env' := by
    have : (recOf kref hd env).length - num(64 + digestBytes) = (1 :: (BitVec.ofNat 8 kref.length :: kref) ++ hd ++ costs.bytes).length := by
      simp only [recOf, List.length_append, le]; omega
    rw [tamper, this, recOf, List.take_left, List.drop_left]; rfl
  have ne : env' ≠ env := by
    obtain _ | ⟨x, t⟩ := env
    · cases le
    · intro e
      have : ~~~x = x := (List.cons.inj e).1
      have := congrArg (·.getLsbD 0) this
      simp at this
  have opens : ∀ a, Ext t₃ a → ∃ y, discloseF W.H (rwOf { W with hard := a } kref ck hd w) (ctx []) env' = .ok y := fun a x => by
    obtain ⟨_, _, -, n', _, _, _, ln', -, e⟩ := E _ x
    have e := congrArg (fun o : Site S.CK S.St S.SK => Record.read.all ((o.made.map (·.record)).headD [])) e
    erw [read_rec h.short l le, read_rec h.short l (length_env rfl ln')] at e
    have e : env = _ := (Record.mk.inj (Except.ok.inj e)).2.2.2
    refine ⟨_, if_pos ⟨le', ?_⟩⟩
    rw [hE, List.drop_left' (by simp [le])]
    conv_rhs => rw [e, encloseF, List.drop_left' (by simp [ln']; rfl)]
    exact loose ..
  erw [Option.getD_some, et]
  refine (op_step' fun a _ => begin_ok (P := Live { W with hard := a } kref Mk) h.short (W := { W with hard := a }) (account := [])
    (x := hashF W.H num(digestBytes) "input" [w]) (k := ck) rfl
    (Φ := fun r _ kind => r = ⟨kref, hd, costs, env'⟩ ∧ kind = .named (some (recOf kref hd env')) false) ?_).bind ?_
  · refine .step (.need rfl) (.map ((verify_okL h.short ck [] _ l le').mono ?_))
    rintro _ ⟨L, a, -, rfl⟩
    exact ⟨_, L, rfl, l, a, ⟨rfl, rfl⟩, rfl⟩
  rintro _ ⟨s, t₄⟩ E₄
  have mono : ∀ a, Ext t₄ a → Ext t₃ a := fun a x => (E₄ a x).1
  obtain ⟨-, _, L', _, -, -, a', ⟨rfl, rfl⟩, e⟩ := E₄ _ (ext_fill t₄)
  clear E₄
  cases e
  have ak' : ∀ a, AskedL { W with hard := a } ck (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L' := fun a =>
    ⟨fun b m => by obtain ⟨⟩ := a'.all b m; constructor <;> assumption, a'.len⟩
  refine Runs.bind (op_step' (g := forging (shOf W) rates₀ true 0 p) (q := .deliver 1 net₀) (Φ := fun _ o => ∃ resp y, o.1 = Except.ok (resp, y) ∧
    (o.2.forged ∧ o.2.Fair true 0 0 p)) fun a x => ?_) fun _ u e => .pure ?_
  · dsimp only [forging, raid]
    refine deliver_ok (W := { W with hard := a }) (b := false) (Mk := Mk) (z := True) (sk := sk) h.short (fun _ _ => id)
      (m := 2) (by exact ⟨rfl, rfl, pr, sm⟩) (by decide) l (ak' a) (by rfl)
      (Ψ := fun o => o.2.forged ∧ o.2.Fair true 0 0 p) fun rs q c cl r _ => ?_
    refine Always.bind (checked_ok pr (ak' a) r) ?_
    rintro _ rfl
    obtain ⟨y, op⟩ := opens a (mono a x)
    erw [op]
    refine .pure _ ⟨?_, ?_⟩
    · simp [robbed, settled, Except.map, Except.isOk, Except.toBool, recOf, ne]
    · simp +contextual [robbed, settled, Site.Fair, Site.guesses, Site.online, hD, or_imp]
  · obtain ⟨-, _, _, -, e⟩ := e _ (ext_fill _)
    exact @decide_eq_true _ (_) e

theorem toy_stretched_forging (ver : Bool) {p D} (hD : Dict 0 p D) : ∃ f,
    (forging (shOf (toyV ver f hard)) rates₀ true 0 p).stretched.play (toy false some) hard
      (Script.adv (toy false some) hard (M := fixed (R := H) f) (forger D)) = PMF.pure true :=
  (exists_echo 4).imp fun f E => stretched_forge (toy_lives ver f hard) hD fun _ _ _ => (E.tag ..).trans (E.tag ..).symm

end Sylvanite.Pw.Raid.Argon
