import Sylvanite.Proof.Math.Passwords.LiveRaidKeeps
import Sylvanite.Witness.Passwords.RaidToy
/-! The liveness games of hardening are lost by a client that refuses honest answers, and by a ledger that keeps its units. -/
namespace Sylvanite.Pw.Raid
open Final Final.Model Recover Harden Limit
variable [Channel]
variable (ver : Bool) (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes)

/-- A check against a made-up record, delivered to the service. -/
noncomputable def probe (w : Bytes) : Plan (toy false fun _ => none) Unit :=
  op (.draw (.pure w)) >>= fun _ => op .key >>= fun _ =>
    op (.verify cfg₀ [] (some (recOf [] Harden.zeros (List.replicate num(64 + digestBytes) 0)))) >>= fun _ => op (.deliver 0 net₀) >>= fun _ => pure ()

theorem probe_runs (w) {g : Game Op Op.Ans Unit} (v : g.σ Unit Unit Unit → Site Unit Unit Unit)
    (n : ∀ q, q.Ans → g.σ Unit Unit Unit → Site Unit Unit Unit → g.σ Unit Unit Unit) (hn : ∀ q a s t, v (n q a s t) = t)
    (e : ∀ q s, g.step q s = (fun o => (o.1, n q o.1 s o.2)) <$> Site.step (shOf (toyV ver f hard)) rates₀ false q (v s))
    {s} (hs : v s = {}) {Φ} (h : ∀ b s t, t.failed = false → Φ () (n (.deliver 0 net₀) (.ok (b, .error .badServer)) s t)) :
    Runs g (Toy false (fun _ => none) f hard) Φ (probe w) s := by
  have lift {α} {Φ : α → Prop} {c : Hon Unit Unit Unit α}
      (h : Always (Live' (toyV ver f hard) [] (fun _ _ => True) _) Φ c) :
      Always (Toy false (fun _ => none) f hard) Φ c := weaken h (toyV_live ver _ f hard)
  have st {q s t Ψ k} (x : v s = t) (a : Always (Toy false (fun _ => none) f hard) Ψ
      (Site.step (shOf (toyV ver f hard)) rates₀ false q t))
      (b : ∀ a t, Ψ (a, t) → Runs g (Toy false (fun _ => none) f hard) Φ (k a) (n q a s t)) :
      Runs g (Toy false (fun _ => none) f hard) Φ (op (S := toy false fun _ => none) q >>= k) s :=
    .op (fun o => ∃ t, Ψ (o.1, t) ∧ o.2 = n q o.1 s t) (by
      rw [e, x]; exact a.bind fun o z => .pure _ ⟨_, z, rfl⟩) fun o ⟨t, z, y⟩ => y ▸ b _ _ z
  refine st hs (Ψ := (· = ((), { pw := some (.pure w, w) }))) (.sample _ _ fun b hb => .pure _ (by
    cases (PMF.mem_support_pure_iff ..).1 hb; rfl)) ?_
  rintro _ _ ⟨⟩
  refine st (hn ..) (lift (key_ok rfl rfl)) ?_
  rintro _ _ ⟨_, pk, _, -, -, e⟩
  cases e
  refine st (hn ..) (lift (begin_ok (W := toyV ver f hard) (by decide) (account := []) (x := hashF (toyV ver f hard).H num(digestBytes) "input" [w]) (k := ()) rfl
    (Φ := fun r L kind => r.handle = Harden.zeros ∧ L.length = 1 ∧ kind = .named (some (recOf [] Harden.zeros (List.replicate num(64 + digestBytes) 0))) false)
    (.step (.need rfl) (.map ((verify_okL (by decide) () [] w (by rfl) (by rfl)).mono ?_))))) ?_
  · rintro _ ⟨L, a, n, rfl⟩
    exact ⟨⟨[], Harden.zeros, costs, List.replicate num(64 + digestBytes) 0⟩, L, rfl, rfl, a, ⟨rfl, n, rfl⟩, rfl⟩
  rintro _ _ ⟨r, L, _, -, l, a, ⟨-, n, rfl⟩, e⟩
  cases e
  refine st (hn ..) (deliver_ok (sk := ()) (m := 0) (by decide) (toyV_live ver _ f hard) (by exact ⟨rfl, rfl, trivial, small₀⟩)
    (by decide) l a (by rfl) (Ψ := fun o => o.1 = .error .badServer ∧ o.2.failed = false) fun rs q c cl r _ => ?_) ?_
  · refine Always.bind (Φ := (· = .error .badServer)) ?_ (by rintro _ rfl; exact .pure _ ⟨rfl, rfl⟩)
    rcases r with _ | ⟨⟨rfl, -⟩, -⟩
    · simp at n
    · exact .query _ _ (by rintro _ rfl; exact .pure _ rfl)
  · rintro _ _ ⟨_, _, rfl, rfl, z⟩
    exact .pure (h _ _ _ z)

/-- `heeded` sees a refusal that `failing` does not count. -/
theorem toy_snubbed (w) :
    (eye (shOf (toyV ver f hard)) rates₀).heeded.play (toy false fun _ => none) hard ((probe w).adv hard f) = PMF.pure true ∧
    (failing (shOf (toyV ver f hard)) rates₀).play (toy false fun _ => none) hard ((probe w).adv hard f) = PMF.pure false := by
  constructor
  · rw [play_from (s := (({} : Site Unit Unit Unit), false)) rfl]
    exact from_eq (toy_obeys _ _ _ _) (probe_runs ver f hard w (g := (eye _ rates₀).heeded) (·.1) (fun q a s t => (t, s.2 || snubbed q a))
      (fun _ _ _ _ => rfl) (fun _ _ => heeded_step ..) rfl fun _ _ _ _ => by
        simp [Eye.heeded, Game.watch, snubbed, bad])
  · rw [play_from (s := ({} : Site Unit Unit Unit)) rfl]
    exact from_eq (toy_obeys _ _ _ _) (probe_runs ver f hard w (g := failing _ rates₀) id (fun _ _ _ t => t) (fun _ _ _ _ => rfl)
      (fun _ _ => (failing_step ..).trans (id_map _).symm) rfl fun _ _ _ e => @decide_eq_false _ (_) (by simp [e]))

/-- A ledger that takes a unit for each delivery and never gives it back. -/
def stingy (r : Rate) : Front Op Op.Ans (Timed Op 1 0 0) (·.1.Ans) where
  ω := Limit.Ledger
  init _ := 0
  step
    | (.deliver j n, _, now), L => match reserve r now L 0 with
      | .error e => pure (.ok ([], .error e), L)
      | .ok L' => (·, L') <$> Comp.ask (R := Op.Ans) (.deliver j n)
    | (q, _), L => (·, L) <$> Comp.ask (R := Op.Ans) q

/-- Behind `stingy` at a rate of one, two deliveries win `live`, whatever the scheme. -/
theorem stingy_starves {Leak} (S : Scheme Bytes H Leak) (shape rates) :
    let q : Timed Op 1 0 0 := (.deliver 0 net₀, 0, ⟨0, le_rfl, le_rfl⟩)
    ((eye shape rates).live ⟨1, 1⟩ (stingy ⟨1, 1⟩)).play S hard (Script.adv S hard (M := fixed (R := H) f)
      (Script.op (RG := (·.1.Ans)) q >>= fun _ => Script.op (RG := (·.1.Ans)) q >>= fun _ => pure ())) = PMF.pure true := by
  intro q
  have e₁ : reserve ⟨1, 1⟩ 0 (fun _ => 0) 0 = .ok (Function.update (fun _ => 0) 0 1) := rfl
  have e₂ : reserve ⟨1, 1⟩ 0 (Function.update (fun _ => 0) 0 1) 0 = .error (.limited 1) := rfl
  refine play_pure (P := fun _ _ => True) (fun _ _ _ _ => trivial)
    (I := (· = ((fun _ => 0, ({} : Site S.CK S.St S.SK)), fun _ => {}, false))) (.pure _ rfl) ?_
  rintro _ rfl
  refine .op (fun o => o.2.1 = (Function.update (fun _ => 0) 0 1, ({} : Site S.CK S.St S.SK)) ∧ (o.2.2.1 0).clock = 0 ∧
    (o.2.2.1 0).lost = []) ?_ ?_
  · simp only [Eye.live, Game.watch, Game.through, stingy, q]
    erw [e₁, Comp.sim_map, Comp.sim_ask, failing_step]
    exact .pure _ ⟨rfl, rfl, rfl⟩
  rintro ⟨_, _, T, y⟩ ⟨rfl, a, b⟩
  refine .op (fun o => o.2.2.2 = true) ?_ fun o z => .pure (by simp [Eye.live, Game.watch, z])
  simp only [Eye.live, Game.watch, Game.through, stingy, q]
  erw [e₂]
  refine .pure _ (Bool.or_eq_true_iff.2 (.inr (@decide_eq_true _ (_) (.inr ⟨rfl, ?_⟩))))
  rintro ⟨t, c, d⟩
  dsimp only at a b c d
  rw [a] at c; rw [b] at d
  simp at c d; omega

end Sylvanite.Pw.Raid
