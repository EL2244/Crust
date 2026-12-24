import Sylvanite.Witness.Passwords.HardenToy
/-! Each hardening game is lost by a weak variant of the toy scheme or of the hash function. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Recover
variable {shw : Bool} {fin : Bytes → Option Bytes} {f : Bytes → Block} {hard : Stretch → Bytes → Bytes → Bytes}

theorem to_toy {α} {Φ : α → Prop} {c : Hon Unit Unit Unit α}
    (h : Always (Live' (toyW shw f hard) [] (fun _ _ => True) (fin [0] = some [0])) Φ c) :
    Always (Toy shw fin f hard) Φ c := weaken h (toy_live shw fin f hard)

theorem toy_base : Base (Toy shw fin f hard) (toyW shw f hard).H hard := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- The output needs no key, so the data key is read with no guess. -/
theorem toy_sealed (off) (w : Bytes) : ∃ A : Adv (fixed (R := H) f) Unit Thief Thief.Ans Bool,
    adv ((sealed (shOf (toyW false f hard)) rates₀ off 0 0 false).play (toy false some) hard A)
      ((sealed (shOf (toyW false f hard)) rates₀ off 0 0 true).play (toy false some) hard A) = 1 :=
  ⟨_, sealed_weak_adv (toy_fine false f hard) (φ := fun _ _ => [0]) (fun _ => rfl) w⟩

/-- One of two passwords is named with certainty and no guess. -/
theorem toy_guessing {off p D} {w₀ w₁ : Bytes} (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) (ne : w₀ ≠ w₁)
    (hD : Dict 1 p D) (hs : D.support ⊆ {w₀, w₁}) : ∃ (f : Bytes → Block) (A : Adv (fixed (R := H) f) Unit Thief Thief.Ans Bytes),
    (guessing (shOf (toyW false f hard)) rates₀ off 0 p).play (toy false some) hard A = PMF.pure true :=
  (exists_tells false hard l₀ l₁ ne).imp fun f t =>
    ⟨_, guessing_weak (toy_fine false f hard) (φ := fun _ _ => [0]) (fun _ => rfl) hD hs t⟩

/-! ### A client that refuses the honest response -/

theorem toy_failing (D : PMF Bytes) : (failing (shOf (toyW shw f hard)) rates₀).play (toy shw fun _ => none) hard
    ((setup (S := toy shw fun _ => none) D fun _ _ => pure ()).adv hard f) = PMF.pure true := by
  unfold failing
  rw [play_from (s := ({} : Site Unit Unit)) rfl]
  refine from_eq (toy_obeys _ _ _ _) ((Runs.step (Ψ := fun o => ∃ w, o = ((), { pw := some (D, w) }))
    (.sample _ _ fun w _ => .pure _ ⟨w, rfl⟩)).bind ?_)
  rintro _ _ ⟨w, ⟨⟩⟩
  refine (Runs.step (to_toy (key_ok (b := false) rfl))).bind ?_
  rintro _ _ ⟨_, pk, _, -, -, e⟩
  cases e
  refine (Runs.step (Ψ := fun o => Site.failed o.2 = true) ?_).bind fun _ _ e => .pure (@decide_eq_true _ (_) e)
  refine Always.bind (exchange_gen (W := toyW shw f hard) (toy_live shw _ f hard) (by decide) (x := hashF (toyW shw f hard).H num(digestBytes) "input" [w])
    (account := []) (Φ := fun r z => r.stretch = costs ∧ z = zeros) (Ψ := fun _ _ res => res = .error .badServer)
    rfl trivial small₀ (by decide) ?_ ?_) ?_
  · exact .step (.check rfl) (.step (.need rfl) (to_toy (enrol_first (by decide) rfl ..)))
  · rintro r _ _ req _ - - - - rfl -
    exact .query _ _ (by rintro _ rfl; exact .pure _ rfl)
  · rintro _ ⟨r, _, req, resp, _, q, c, -, rfl, -, -, rfl⟩
    exact .pure _ rfl

/-! ### The malicious service -/

abbrev Trick := Script Unit Unit Unit Rogue Rogue.Ans
def run (q : Rogue) : Trick q.Ans := Script.op q

theorem load_toy {s : Shop Unit Unit} : Always (Toy shw fin f hard) (· = (true, { s with keys := s.keys ++ [([], ())] }))
    (Shop.step (shOf (toyW shw f hard)) (.load [] []) s) := .query _ _ (by rintro _ rfl; exact .pure _ rfl)

theorem rw_toy {p : Waiting Unit} {c y} (e : p.states = [((), 1)]) (h : fin [c] = some y) :
    Ok (Toy shw fin f hard) (p.rw [c]) (· = rwF (toyW shw f hard).H hard p.record.stretch p.record.kref p.tag p.x y) := by
  refine .step (a := y) ?_ (toy_base.rw ..)
  rw [e]
  refine .step (a := ([y], [])) ?_ (.step (.need rfl) (.step (.check (by simp)) (.pure rfl)))
  refine .step (.check rfl) ((Ok.call _).bind fun z hz => ?_)
  cases hz.trans h
  exact .step (.need rfl) (.step (.pure rfl) (.pure rfl))

theorem verified_toy {p : Waiting Unit} {stale resp rw} (h : Ok (Toy shw fin f hard) (p.rw resp) (· = rw)) :
    Always (Toy shw fin f hard) (· = (discloseF (toyW shw f hard).H rw (ctx p.account) p.record.envelope).map fun z =>
      ⟨z, p.account, p.record.handle, if stale then some p.x else none⟩) (verified p stale resp).run := by
  refine Always.bind h ?_
  rintro _ ⟨_, rfl, rfl⟩
  refine Always.bind (toy_base.disclose ..) ?_
  rintro _ rfl
  cases discloseF (toyW shw f hard).H _ _ _ <;> exact .pure _ rfl

theorem begin_toy {s : Shop Unit Unit} {d : Bytes} (ld : d.length = 32) (ks : s.keys = [([], ())]) {first}
    {Φ : Bytes × Job Unit → Prop} (h : Ok (Toy shw fin f hard) (first { web₀ [] () with decoy := d }) Φ) :
    Always (Toy shw fin f hard) (fun o => ∃ a, Φ a ∧ o = (.ok a.1, { s with jobs := s.jobs ++ [some a.2] }))
      (s.begin { cfg₀ with decoy := d } first) := by
  refine Always.bind (Ok.step (a := { web₀ [] () with decoy := d }) (.step (.check (by simp [cfg₀, ld]; rfl))
    (.step (.need (a := ([], ())) (by simp [ks, cfg₀])) (.pure rfl))) h) ?_
  rintro _ ⟨a, rfl, e⟩
  exact .pure _ ⟨a, e, rfl⟩

/-- With a constant hash function a check without a record succeeds. -/
theorem toy_binding : (binding (shOf (toyW shw (fun _ _ => 0) hard))).play (toy shw some) hard
    (Script.adv (toy shw some) hard (M := fixed (R := H) fun _ _ => 0)
      (run (.load [] []) >>= fun _ => run (.verify cfg₀ [] [] none) >>= fun _ => run (.finish 0 [0]) >>= fun _ =>
        pure ())) = PMF.pure true := by
  rw [play_from (s := ({} : Shop Unit Unit)) rfl]
  refine from_eq (toy_obeys _ _ _ _) ((Runs.step load_toy).bind ?_)
  rintro _ _ ⟨⟩
  refine (Runs.step (begin_toy (d := List.replicate 32 0) rfl rfl (Φ := fun a => ∃ x t h,
    a.2 = ⟨⟨[], x, t, (web₀ [] ()).blank h, [((), 1)]⟩, [], .inr (none, false)⟩) ?_)).bind ?_
  · refine Ok.bind (Φ := fun a => ∃ x t h, a.2 = (⟨[], x, t, (web₀ [] ()).blank h, [((), 1)]⟩, false)) ?_ ?_
    · refine .step (toy_base.hash ..) (.step (.pure rfl) (.step (toy_base.hash ..) ?_))
      refine Ok.bind (to_toy (start_ok (by decide) () [] _ (r := (web₀ [] ()).blank _) rfl (length_hashF _ (by decide) ..))) ?_
      rintro _ ⟨req, _, -, rfl⟩
      exact .pure ⟨_, _, _, rfl⟩
    · rintro ⟨_, _⟩ ⟨x, t, h, rfl⟩
      exact .pure ⟨x, t, h, rfl⟩
  rintro _ _ ⟨⟨_, _⟩, ⟨x, t, h, rfl⟩, ⟨⟩⟩
  refine (Runs.step (Ψ := fun o => ∃ l ∈ Shop.log o.2, l.record = []) ?_).bind fun _ _ ⟨l, m, e⟩ =>
    .pure (List.any_eq_true.2 ⟨l, m, decide_eq_true (.inl e)⟩)
  refine Always.bind (verified_toy (rw_toy rfl rfl)) ?_
  rintro _ rfl
  have z : first num(digestBytes) (fun _ => 0) = (List.replicate num(64 + digestBytes) 0).drop 64 := by decide
  rw [discloseF, if_pos (And.intro (by rfl) (by exact z))]
  exact .pure _ ⟨_, .head _, rfl⟩

theorem enrol_toy {s : Shop Unit Unit} {d : Bytes} (ld : d.length = 32) (ks : s.keys = [([], ())]) (w) :
    Always (Toy shw fin f hard) (fun o => ∃ (h : Bytes) (e : Bytes), h.length = 32 ∧
      let x := hashF (toyW shw f hard).H num(digestBytes) "input" [w]
      o = (.ok (msgOf [] h (reqOf shw x)), { s with jobs := s.jobs ++
        [some ⟨⟨[], x, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inl zeros⟩] }))
      (Shop.step (shOf (toyW shw f hard)) (.enrol { cfg₀ with decoy := d } [] w zeros) s) := by
  refine (begin_toy ld ks (Φ := fun a => ∃ (h : Bytes) (e : Bytes), h.length = 32 ∧
    a = (msgOf [] h (reqOf shw (hashF (toyW shw f hard).H num(digestBytes) "input" [w])),
      ⟨⟨[], hashF (toyW shw f hard).H num(digestBytes) "input" [w], tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inl zeros⟩)) ?_).mono ?_
  · refine .step (.check rfl) (Ok.bind (to_toy (enrol_first (by decide) rfl () [] w zeros)) ?_)
    rintro ⟨_, _, _⟩ ⟨⟨_, h, _, e⟩, _, _, rfl, l, ⟨rfl, rfl⟩, ⟨rfl, -⟩, ⟨⟩⟩
    exact .pure ⟨h, e, l, rfl⟩
  · rintro _ ⟨_, ⟨h, e, l, rfl⟩, rfl⟩
    exact ⟨h, e, l, rfl⟩

/-- A client that takes any response calls the right password wrong. -/
theorem toy_denying (E : Echo 5 fun s => f (domain ++ s)) (w : Bytes) :
    (denying (shOf (toyW shw f hard))).play (toy shw some) hard (Script.adv (toy shw some) hard (M := fixed (R := H) f)
      (run (.load [] []) >>= fun _ => run (.enrol cfg₀ [] w zeros) >>= fun _ => run (.finish 0 [0]) >>= fun r =>
        run (.verify cfg₀ [] w r.toOption) >>= fun _ => run (.finish 1 [1]) >>= fun _ => pure ())) = PMF.pure true := by
  rw [play_from (s := ({} : Shop Unit Unit)) rfl]
  refine from_eq (toy_obeys _ _ _ _) ((Runs.step load_toy).bind ?_)
  rintro _ _ ⟨⟩
  refine (Runs.step (enrol_toy (d := List.replicate 32 0) rfl rfl w)).bind ?_
  rintro _ _ ⟨h, e, l, ⟨⟩⟩
  generalize hx : hashF (toyW shw f hard).H num(digestBytes) "input" [w] = x
  refine (Runs.step (Ψ := fun o => ∃ n : Bytes, n.length = 32 ∧
    let r := recOf [] h (encloseF (toyW shw f hard).H (rwF (toyW shw f hard).H hard costs [] (tagOf h) x [0]) (ctx []) zeros n)
    o = (.ok r, ({ keys := [([], ())], jobs := [none], log := [⟨r, tagOf h, [], w, zeros⟩] } : Shop Unit Unit))) ?_).bind ?_
  · refine Always.bind (Ok.step (rw_toy rfl rfl) ((toy_base.enclose _ _ rfl).bind (Ψ := fun r => ∃ n : Bytes, n.length = 32 ∧
      r = recOf [] h (encloseF (toyW shw f hard).H (rwF (toyW shw f hard).H hard costs [] (tagOf h) x [0]) (ctx []) zeros n)) ?_)) ?_
    · rintro _ ⟨n, ln, rfl⟩
      exact (Ok.lift rfl).mono (by rintro _ rfl; exact ⟨n, ln, rfl⟩)
    · rintro _ ⟨_, rfl, n, ln, rfl⟩
      exact .pure _ ⟨n, ln, rfl⟩
  rintro _ _ ⟨n, ln, ⟨⟩⟩
  generalize he : encloseF (toyW shw f hard).H _ (ctx []) zeros n = env
  have le : env.length = num(64 + digestBytes) := he ▸ length_env rfl ln
  refine (Runs.step (begin_toy (d := List.replicate 32 0) rfl rfl (Φ := fun a =>
    a.2 = ⟨⟨[], x, tagOf h, ⟨[], h, costs, env⟩, [((), 1)]⟩, w, .inr (some (recOf [] h env), false)⟩) ?_)).bind ?_
  · refine Ok.bind (to_toy (verify_ok (by decide) () [] w l le)) ?_
    rintro _ ⟨_, _, -, rfl⟩
    exact .pure (hx ▸ rfl)
  rintro _ _ ⟨⟨_, _⟩, rfl, ⟨⟩⟩
  refine (Runs.step (Ψ := fun o => (denying (shOf (toyW shw f hard))).judge (SK := Unit) () o.2 = true) ?_).bind
    fun _ _ e => .pure e
  refine Always.bind (verified_toy (rw_toy rfl rfl)) ?_
  rintro _ rfl
  subst he
  erw [E.closed (by simp only [rwF, toyW, E.rw]; exact (by decide : Recover.norm num(digestBytes) (Recover.norm num(digestBytes) [1]) ≠ Recover.norm num(digestBytes) (Recover.norm num(digestBytes) [0])))]
  exact .pure _ (by simp [denying, rogue, Except.map])

/-- If requests show the input, the service tells the passwords apart. -/
theorem toy_oblivious {w₀ w₁ : Bytes}
    (ne : hashF (toyW true f hard).H num(digestBytes) "input" [w₀] ≠ hashF (toyW true f hard).H num(digestBytes) "input" [w₁]) (b : Bool) :
    (oblivious (shOf (toyW true f hard)) b).play (toy true some) hard
      (Script.adv (toy true some) hard (M := fixed (R := H) f) (Script.op (.load [] []) >>= fun _ =>
        Script.op (RG := Blind.Ans) (.enrol cfg₀ ([], []) (w₀, w₁) (zeros, zeros)) >>= fun m =>
        pure (decide ((m.toOption.getD []).drop 37 = hashF (toyW true f hard).H num(digestBytes) "input" [w₁])))) = PMF.pure b := by
  refine play_pure (toy_obeys _ _ _ _) (I := fun s => ∃ d : Bytes, d.length = 32 ∧ s = ({ decoy := d } : Back Unit Unit))
    (.query _ _ fun d l => .pure _ ⟨d, l, rfl⟩) ?_
  rintro _ ⟨d, ld, rfl⟩
  refine (Runs.step (Ψ := (· = (true, ({ decoy := d, shop := { keys := [([], ())] } } : Back Unit Unit))))
    (Always.bind load_toy (by rintro _ rfl; exact .pure _ rfl))).bind ?_
  rintro _ _ ⟨⟩
  refine (Runs.step (Ψ := fun o => (o.1.toOption.getD []).drop 37 =
    hashF (toyW true f hard).H num(digestBytes) "input" [if b then w₁ else w₀]) ?_).bind fun m _ e => .pure ?_
  · refine Always.bind (Φ := fun o => (o.1.toOption.getD []).drop 37 =
      hashF (toyW true f hard).H num(digestBytes) "input" [if b then w₁ else w₀]) ?_ fun _ e => .pure _ e
    have : Back.pick b (zeros, zeros) = zeros ∧ Back.pick b (([], []) : Bytes × Bytes) = [] := by cases b <;> exact ⟨rfl, rfl⟩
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
