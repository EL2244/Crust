import Pingo.Powers.Witness.Ideal
/-! # A control in the game: the test of Verdict is needed -/
noncomputable section
namespace Pingo.Powers.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal
variable {G : Setting}

/-- The engine with the test of Verdict dropped. -/
def noTest : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)
  | .verdict i ν _, s =>
    match s.runs i ν with
    | .live L j v => if v.len < 31 then pure ((), s) else
        pure ((), { s with runs := s.runs.set i ν (.passed v.pid (powers L v.seen (Setting.points L j s.table v.pid))) })
    | _ => pure ((), s)
  | c, s => engine c s

/-- Its host over the oracles. -/
def lh (G : Setting) : (c : G.Call) → G.Real × Tb G → PMF (Call.Ans G c × G.Real × Tb G) := under (ro (Hash.law G)) noTest

/-- The real world with that engine. -/
def loose (G : Setting) : Env G.Call (Call.Ans G) := ⟨G.real.σ, G.real.start, lh G⟩

/-- The same reply, `n` times. -/
def feed (i : G.Party) (ν : G.Nonce) (e : G.Str) : ℕ → Prog G.Call (Call.Ans G) Unit
  | 0 => pure ()
  | n + 1 => call (Call.reply i ν e) >>= fun _ => feed i ν e n

/-- One holder alone is started, gets 31 made-up replies and any reply to Verdict. Has it passed? -/
def lone (i : G.Party) (name : G.Nonce → G.Name) (e : G.Str) : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.fix 0)
  let d ← call (Call.draw i)
  let ν := d.getD (Classical.arbitrary _)
  let _ ← call (Call.start i ν (name ν))
  feed i ν e 31
  let _ ← call (Call.verdict i ν 0)
  let r ← call (Call.result i ν)
  pure (r.isSome = true)

variable {L : G.Lay} {j : Fin G.T} {name : G.Nonce → G.Name} {e : G.Str}

theorem lh_mem {c : G.Call} {s : G.Real} {T : Tb G} {r} (hr : r ∈ (lawWith (lh G) (call c) (s, T)).support) :
    ∃ a ∈ (lawWith (ro (Hash.law G)) (noTest c s) T).support, (a.1.1, a.1.2, a.2) = r := by
  rw [lawWith_call] at hr
  exact (PMF.mem_support_map_iff _ _ _).1 hr

theorem feed_loose (he : ∀ r, ∃ m, G.read L r e = some m) {i : G.Party} {ν : G.Nonce} : ∀ (n : ℕ) (s : G.Real) (T : Tb G) (v : G.View),
    s.runs i ν = .live L j v → v.len + n ≤ 31 → ∀ r ∈ (lawWith (lh G) (feed i ν e n) (s, T)).support,
      ∃ v', r.2.1.runs i ν = .live L j v' ∧ v'.len = v.len + n
  | 0, s, T, v, hs, _, r, hr => by
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨v, hs, rfl⟩
  | n + 1, s, T, v, hs, le, r, hr => by
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, rfl⟩ := lh_mem ha
    obtain ⟨m, hm⟩ := he (v.len + 1)
    simp only [noTest, engine, hs, if_pos (show v.len < 31 by omega), advance, hm, bind_assoc, pure_bind] at hb
    obtain ⟨c, -, hb⟩ := mem_lawWith_seq.1 hb
    obtain rfl := mem_lawWith_pure.1 hb
    obtain ⟨v', h1, h2⟩ := feed_loose he n _ _ _ (set_self ..) (by simp [View.len, View.snoc] at le ⊢; omega) r hr
    exact ⟨v', h1, by rw [h2]; simp [View.len, View.snoc]; omega⟩

theorem lone_loose (hj : Honest L j) (hn : ∀ ν, G.parse (name ν) = some (L, fun _ => ν)) (he : ∀ r, ∃ m, G.read L r e = some m) :
    1 ≤ mean ((loose G).law (lone (L.S j) name e)) ind := by
  rw [Env.mean_law]
  refine le_of_le_of_eq ?_ (mean_bind _ _ _).symm
  refine le_mean _ fun hid _ => le_of_le_of_eq ?_ ((mean_map _ _ _).trans (mean_pure _ _)).symm
  refine le_mean _ fun r hr => (ind_pos ?_).ge
  change r ∈ (lawWith (lh G) _ _).support at hr
  obtain ⟨r0, h0, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨a0, h1, rfl⟩ := lh_mem h0
  obtain rfl := mem_lawWith_pure.1 h1
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨a, ha, rfl⟩ := lh_mem hd
  simp only [noTest, engine, Runs.draw] at ha
  rw [if_pos ⟨hj, rfl⟩] at ha
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
  obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hb
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, rfl⟩ := lh_mem hy
  simp only [noTest, engine, if_true, Option.getD_some, set_self, opens_of (hn c.1) j] at hz
  obtain ⟨w, -, hz⟩ := mem_lawWith_seq.1 hz
  obtain rfl := mem_lawWith_pure.1 hz
  obtain ⟨⟨u, s, T⟩, hu, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨v', h1, h2⟩ := feed_loose (j := j) he 31 _ _ ⟨w.1, []⟩ (set_self ..) (by simp [View.len]) _ hu
  have h3 : ¬ v'.len < 31 := by rw [h2]; simp [View.len]
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x', hx', rfl⟩ := lh_mem hx
  simp only [Option.getD_some] at h1 hx' hr
  simp only [noTest, h1, if_neg h3] at hx'
  obtain rfl := mem_lawWith_pure.1 hx'
  obtain ⟨q, hq, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨q', hq', rfl⟩ := lh_mem hq
  obtain rfl := mem_lawWith_pure.1 hq'
  obtain rfl := mem_lawWith_pure.1 hr
  simp [set_self, Run.output]

theorem host_mem {c : G.Call} {t : Both G} {r} (hr : r ∈ (lawWith host (call c) t).support) : r ∈ (host c t).support := by
  rwa [lawWith_call] at hr

theorem feed_ideal {i : G.Party} {ν : G.Nonce} : ∀ (n : ℕ) (t : Both G), ∀ r ∈ (lawWith host (feed i ν e n) t).support, r.2.2.1 = t.2.1
  | 0, t, r, hr => by rw [mem_lawWith_pure.1 hr]
  | n + 1, t, r, hr => by
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [feed_ideal n _ r hr]
    replace ha := host_mem ha
    simp only [host] at ha
    split at ha
    · split_ifs at ha
      · obtain ⟨b, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
        split at ha
        · rw [(PMF.mem_support_pure_iff _ _).1 ha]
        · obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
          rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 ha]
    · rw [(PMF.mem_support_pure_iff _ _).1 ha]

theorem lone_ideal (hj : Honest L j) {l : Fin G.T} (hl : Honest L l) (ne : l ≠ j) (hn : ∀ ν, G.parse (name ν) = some (L, fun _ => ν)) :
    mean (G.ideal.law (lone (L.S j) name e)) ind ≤ 0 := by
  rw [Env.mean_law, show G.ideal.answer = host from funext fun c => funext fun t => ideal_answer c t]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun own _ => (mean_map _ _ _).le.trans ((mean_bind _ _ _).le.trans
    (mean_le _ fun t _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))))
  refine mean_le _ fun r hr => (ind_neg ?_).le
  change r ∈ (lawWith (σ := Both G) host _ _).support at hr
  obtain ⟨r0, h0, hr⟩ := mem_lawWith_seq.1 hr
  replace h0 := host_mem h0
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h0
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  replace hd := host_mem hd
  simp only [host] at hd
  rw [if_pos ⟨hj, rfl⟩] at hd
  obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  replace hy := host_mem hy
  simp only [host, if_true, Option.getD_some, set_self, opens_of (hn ν) j] at hy
  obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨⟨u, s, φ, T⟩, hu, hr⟩ := mem_lawWith_seq.1 hr
  have k := feed_ideal 31 _ _ hu
  simp only at k
  have k1 : (φ.runs (L.S j) ν).output = none := by rw [k]; simp [begun, set_self, Run.output]
  have k2 : ∀ y, ((judge φ (L.S j) ν y).runs (L.S j) ν).output = none := fun y => by
    rw [k]
    cases y with
    | none => simp [judge, begun, set_self, Run.output]
    | some y =>
      simp only [judge, begun, set_self, update_self, poolOf, Option.getD_none]
      rw [if_neg fun h => ne (L.S.injective (by simpa using h l hl))]
      simp [set_self, Run.output]
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  have k3 : (x.2.2.1.runs (L.S j) ν).output = none := by
    replace hx := host_mem hx
    simp only [host, Option.getD_some] at hx
    split at hx
    · rename_i L' j' v' _
      by_cases h : v'.len < 31
      · rw [if_pos h] at hx; rw [(PMF.mem_support_pure_iff _ _).1 hx]; exact k1
      · rw [if_neg h] at hx; rw [(PMF.mem_support_pure_iff _ _).1 hx]; exact k2 _
    · rw [(PMF.mem_support_pure_iff _ _).1 hx]; exact k1
  obtain ⟨q, hq, hr⟩ := mem_lawWith_seq.1 hr
  replace hq := host_mem hq
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hq
  obtain rfl := mem_lawWith_pure.1 hr
  simp only [Option.getD_some, k3]
  simp

theorem feed_calls {o : G.Call → Bool} {k : ℕ} {i : G.Party} {ν : G.Nonce} (h : (o (.reply i ν e)).toNat ≤ k) :
    ∀ n, (feed i ν e n).Calls o (n * k)
  | 0 => trivial
  | n + 1 => Prog.Calls.bind_le (a := k) (b := n * k) ⟨h, fun _ => trivial⟩ (fun _ => feed_calls h n) (by ring_nf; rfl)

theorem tail_calls {o : G.Call → Bool} {k : ℕ} (i : G.Party) (ν : G.Nonce) (h : (o (.reply i ν e)).toNat ≤ k)
    (h1 : o (.verdict i ν 0) = false) (h2 : o (.result i ν) = false) :
    (feed i ν e 31 >>= fun _ => call (Call.verdict i ν 0) >>= fun _ => call (Call.result i ν) >>= fun r : Option G.Output =>
      (pure (r.isSome = true) : Prog G.Call (Call.Ans G) Prop)).Calls o (31 * k + 0) :=
  Prog.Calls.bind (feed_calls h 31) fun _ => ⟨by simp [h1], fun _ => ⟨by simp [h2], fun _ => trivial⟩⟩

theorem lone_hashes (i : G.Party) : (lone i name e).Calls Call.hashes 32 :=
  ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨by simp [Call.hashes], fun _ => tail_calls (k := 1) i _ le_rfl rfl rfl⟩⟩⟩

theorem lone_draws (i : G.Party) : (lone i name e).Calls Call.draws 1 :=
  ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => tail_calls (k := 0) i _ le_rfl rfl rfl⟩⟩⟩

/-- **No test of Verdict.** A holder then passes on made-up replies. The ideal world never allows this, and the engine with its test
allows it within the bound. -/
theorem noTest_seen : ∃ (G : Setting) (A : Prog G.Call (Call.Ans G) Prop), G.T = 3 ∧ G.Ok ∧ G.Printed ∧ A.Calls Call.hashes 32 ∧
    A.Calls Call.draws 1 ∧ 1 ≤ mean ((loose G).law A) ind ∧ mean (G.ideal.law A) ind ≤ 0 ∧
      mean (G.real.law A) ind ≤ .ofReal (bound 32 1) := by
  let G := setting 3 3 1 (by norm_num) {2}
  let L : G.Lay := ⟨Function.Embedding.refl _, univ⟩
  have h0 : Honest L (0 : Fin 3) := by show (0 : Fin 3) ∉ ({2} : Finset (Fin 3)); decide
  have h1 : Honest L (1 : Fin 3) := by show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)); decide
  have ok : G.Ok := ⟨le_rfl, le_rfl, le_rfl⟩
  have pr : G.Printed := setting_printed _ _
  have he : ∀ r, ∃ m, G.read L r (fun _ => 0) = some m := fun r => ⟨fun _ => 0,
    if_pos (funext fun p => by simp [keep])⟩
  have b := lone_ideal (L := L) (name := fun ν => (true, L, fun _ => ν)) (e := fun _ => 0) h0 h1
    (show (1 : Fin 3) ≠ 0 by decide) fun _ => rfl
  refine ⟨G, _, rfl, ok, pr, lone_hashes _, lone_draws _, lone_loose h0 (fun _ => rfl) he, b, ?_⟩
  have c := (Coupled.of_statDist (Powers.realizes G ok pr _ (lone (L.S (0 : Fin 3)) (fun ν => (true, L, fun _ => ν)) fun _ => 0) 32 1
    (lone_hashes _) (lone_draws _))).mean_le' (F := ind) fun _ => ind_le_one _
  rw [one_mul] at c
  exact c.trans ((add_le_add_left b _).trans (zero_add _).le)

end Pingo.Powers.Witness
