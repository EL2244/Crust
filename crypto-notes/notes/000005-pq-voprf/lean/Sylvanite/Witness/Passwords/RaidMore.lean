import Sylvanite.Witness.Passwords.RaidToy
import Sylvanite.Witness.Passwords.HardenWeak
import Sylvanite.Spec.Passwords.HardenNames
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! More witnesses: a reply without the key, a web server that drops the data key, and requests that show the input. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Recover Harden
variable (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes)

/-! ### A malleable scheme that is called verifiable -/

noncomputable def maul (D : PMF Bytes) : Plan (toy false some) Unit :=
  op (.draw D) >>= fun _ => op .key >>= fun _ => op (.enrol cfg₀ [] Harden.zeros Harden.ones) >>= fun _ => op (.reply 0 [1]) >>= fun _ =>
    op (.again cfg₀ 0 none) >>= fun _ => op (.deliver 1 net₀) >>= fun _ => pure ()

section
attribute [local instance] Channel.opened
/-- The toy's honest runs succeed (`honest_run`), but its client takes any response. A reply without the key at the
enrolment makes a record that the password does not open. -/
theorem toy_maul (D : PMF Bytes) : ∃ f : Bytes → Block,
    (failing (shOf (toyV true f hard)) rates₀).play (toy false some) hard ((maul D).adv hard f) = PMF.pure true := by
  obtain ⟨f, E⟩ := exists_echo 5
  refine ⟨f, ?_⟩
  rw [failing_eq]
  have lv := toyV_live true some f hard
  have lift {α} {Φ : α → Prop} {c : Hon Unit Unit Unit α}
      (h : Always (Live' (toyV true f hard) [] (fun _ _ => True) (some [(0 : Byte)] = some [0])) Φ c) :
      Always (Toy false some f hard) Φ c := weaken h lv
  rw [play_from (s := ({} : Site Unit Unit Unit)) rfl]
  refine (from_draw (S := toy false some) (W := toyV true f hard) _).trans ?_
  rw [← PMF.bind_const D (PMF.pure true)]
  refine congrArg _ (funext fun w => from_eq (toy_obeys _ _ _ _) ?_)
  refine stepR (S := toy false some) (W := toyV true f hard) (lift (key_ok rfl rfl)) ?_
  rintro _ _ ⟨_, pk, _, -, -, e⟩
  cases e
  refine stepR (S := toy false some) (W := toyV true f hard) (lift (enrol_ok (by decide) (by rfl) (by rfl) rfl rfl)) ?_
  rintro _ _ ⟨hd, L, l, a, n, e⟩
  cases e
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 n
  generalize hx : hashF (toyV true f hard).H num(digestBytes) "input" [w] = x
  refine stepR (S := toy false some) (W := toyV true f hard) (Ψ := fun o => ∃ n : Bytes, n.length = 32 ∧ o.2 =
    { secrets := [([], ())], keys := [([], ())], pw := some (D, w), jobs := [none], mine := [([], tagOf hd, y.1)]
      made := [⟨[], [], [], tagOf hd, recOf [] hd (encloseF (toyV true f hard).H
        (rwF (toyV true f hard).H hard costs [] (tagOf hd) x [1]) (ctx []) Harden.zeros n), Harden.zeros, false⟩] }) ?_ ?_
  · refine Always.bind (Φ := fun o => ∃ n : Bytes, n.length = 32 ∧ o.2 = ({
      secrets := [([], ())], keys := [([], ())], pw := some (D, w), jobs := [none], mine := [([], tagOf hd, y.1)]
      made := [⟨[], [], [], tagOf hd, recOf [] hd (encloseF (toyV true f hard).H
        (rwF (toyV true f hard).H hard costs [] (tagOf hd) x [1]) (ctx []) Harden.zeros n), Harden.zeros, false⟩] } : Site Unit Unit Unit)) ?_ ?_
    · refine Always.bind (Ok.step (rw_toy rfl rfl) ((toy_base.enclose _ _ rfl).bind (Ψ := fun r => ∃ n : Bytes, n.length = 32 ∧
        r = recOf [] hd (encloseF (toyV true f hard).H (rwF (toyV true f hard).H hard costs [] (tagOf hd) x [1]) (ctx []) Harden.zeros n)) ?_)) ?_
      · rintro _ ⟨n, ln, rfl⟩
        exact (Ok.lift rfl).mono (by rintro _ rfl; exact ⟨n, ln, rfl⟩)
      · rintro _ ⟨_, rfl, n, ln, rfl⟩
        exact .pure _ ⟨n, ln, rfl⟩
    · rintro ⟨_, _⟩ ⟨n, ln, e⟩
      cases e
      exact .pure _ ⟨n, ln, rfl⟩
  rintro _ _ ⟨n, ln, e⟩
  cases e
  generalize he : encloseF (toyV true f hard).H _ (ctx []) Harden.zeros n = env
  have le : env.length = num(64 + digestBytes) := he ▸ length_env rfl ln
  refine stepR (S := toy false some) (W := toyV true f hard) (begin_ok (by decide) (W := toyV true f hard) (account := [])
    (x := hashF (toyV true f hard).H num(digestBytes) "input" [w]) (k := ()) rfl
    (Φ := fun r _ kind => r = ⟨[], hd, costs, env⟩ ∧ kind = .own 0 true false) ?_) ?_
  · refine .step (.need rfl) (.map (lift (verify_okL (by decide) () [] _ l le) |> fun h => Ok.mono h ?_))
    rintro _ ⟨L, a, -, rfl⟩
    exact ⟨_, L, rfl, l, a, ⟨rfl, rfl⟩, rfl⟩
  rintro _ _ ⟨_, L, _, -, -, a, ⟨rfl, rfl⟩, e⟩
  cases e
  refine stepR (S := toy false some) (W := toyV true f hard) (deliver_ok (sk := ()) (m := 0) (by decide) lv
    (by exact ⟨rfl, rfl, trivial, small₀⟩) (by decide) l a (by rfl) (Ψ := fun o => o.2.failed) fun rs q c cl r _ => ?_)
    fun _ _ ⟨_, _, _, e⟩ => .pure (@decide_eq_true _ (_) e)
  refine Always.bind (weaken (checked_ok (kref := []) (Mk := fun _ _ => True) trivial a r) fun q r h => by
    have := lv q r h; rwa [eq_self] at this) ?_
  rintro _ rfl
  subst he
  erw [E.closed (by simp only [rwOf, rwF, toyV, toyW, E.rw]; exact (by decide : Recover.norm num(digestBytes) (Recover.norm num(digestBytes) [0]) ≠ Recover.norm num(digestBytes) (Recover.norm num(digestBytes) [1])))]
  exact .pure _ rfl
end

variable [Channel]

/-! ### A web server that drops the data key -/

/-- `failing` with an enrolment that seals `s₁` where it was given `s₀`. -/
noncomputable def careless (shape : Bytes → Option Shape) (rates : Rate × Rate) : Game Op Op.Ans Unit :=
  { failing shape rates with
    step := fun q s => (fun o => (o.1, { o.2 with failed := o.2.failed || o.2.drifts false q s })) <$>
      Site.step shape rates true q s }

theorem toy_drifts (ver : Bool) (D : PMF Bytes) : (careless (shOf (toyV ver f hard)) rates₀).play (toy false some) hard
    (Plan.adv (S := toy false some) hard f (op (.draw D) >>= fun _ => op .key >>= fun _ =>
      op (.enrol cfg₀ [] Harden.zeros Harden.ones) >>= fun _ => pure ())) = PMF.pure true := by
  have h := toy_lives ver f hard
  rw [play_from (s := ({} : Site Unit Unit Unit)) rfl]
  refine from_eq h.obeys ?_
  refine (Runs.step (Ψ := fun o => ∃ w, o.2 = ({ pw := some (D, w) } : Site Unit Unit Unit))
    (.sample _ _ fun w _ => .pure _ ⟨w, rfl⟩)).bind ?_
  rintro _ _ ⟨w, e⟩
  cases e
  refine (Runs.step (Ψ := fun o => o.2 = ({ pw := some (D, w), secrets := [([], ())], keys := [([], ())] } : Site Unit Unit Unit))
    (Always.bind (key_ok (W := toyV ver f hard) rfl rfl) (by rintro _ ⟨_, _, _, -, -, rfl⟩; exact .pure _ rfl))).bind ?_
  rintro _ _ e
  cases e
  refine (Runs.step (Ψ := fun o => (o.2 : Site Unit Unit Unit).failed = true)
    (Always.bind (enrol_ok (W := toyV ver f hard) (by decide) rfl rfl rfl rfl) ?_)).bind fun _ _ e => .pure (@decide_eq_true _ (_) e)
  rintro _ ⟨hd, L, -, -, -, rfl⟩
  exact .pure _ (show ((false || decide (¬ ([] : Bytes) = [] ∨ decide (Harden.ones ≠ Harden.zeros) = true ∨ false = true)) || false) = true by decide)


end Sylvanite.Pw.Raid

namespace Sylvanite.Pw.Harden
open Final Final.Model Recover
variable {f : Bytes → Block} {hard : Stretch → Bytes → Bytes → Bytes}

/-- If requests show the input, the service tells the passwords apart, whatever the decoy secret. -/
theorem toy_unveiled {w₀ w₁ d : Bytes} (ld : d.length = 32)
    (ne : hashF (toyW true f hard).H num(digestBytes) "input" [w₀] ≠ hashF (toyW true f hard).H num(digestBytes) "input" [w₁]) (b : Bool) :
    (unveiled (shOf (toyW true f hard)) d b).play (toy true some) hard
      (Script.adv (toy true some) hard (M := fixed (R := H) f) (Script.op (.load [] []) >>= fun _ =>
        Script.op (RG := Blind.Ans) (.enrol cfg₀ ([], []) (w₀, w₁) (Harden.zeros, Harden.zeros)) >>= fun m =>
        pure (decide ((m.toOption.getD []).drop 37 = hashF (toyW true f hard).H num(digestBytes) "input" [w₁])))) = PMF.pure b := by
  refine play_pure (toy_obeys _ _ _ _) (I := (· = ({ decoy := d } : Back Unit Unit))) (.pure _ rfl) ?_
  rintro _ rfl
  refine (Runs.step (Ψ := (· = (true, ({ decoy := d, shop := { keys := [([], ())] } } : Back Unit Unit))))
    (Always.bind load_toy (by rintro _ rfl; exact .pure _ rfl))).bind ?_
  rintro _ _ ⟨⟩
  refine (Runs.step (Ψ := fun o => (o.1.toOption.getD []).drop 37 =
    hashF (toyW true f hard).H num(digestBytes) "input" [if b then w₁ else w₀]) ?_).bind fun m _ e => .pure ?_
  · refine Always.bind (Φ := fun o => (o.1.toOption.getD []).drop 37 =
      hashF (toyW true f hard).H num(digestBytes) "input" [if b then w₁ else w₀]) ?_ fun _ e => .pure _ e
    have : Back.pick b (Harden.zeros, Harden.zeros) = Harden.zeros ∧ Back.pick b (([], []) : Bytes × Bytes) = [] := by cases b <;> exact ⟨rfl, rfl⟩
    rw [this.1, this.2]
    refine (enrol_toy ld rfl _).mono ?_
    rintro _ ⟨h, e, l, rfl⟩
    change (h ++ [0] ++ (be32 _ ++ _)).drop 37 = _
    rw [← List.append_assoc, List.drop_left' (by simp [l])]
    exact norm_eq (length_hashF _ (by decide) ..)
  · change decide (_ = _) = b
    rw [e]
    cases b <;> simp [ne]

end Sylvanite.Pw.Harden
