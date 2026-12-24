import LedgerRules.SessionSafety
/-! Histories: sessions and lone runs on any servers, voids, growth, reorgs; any earlier cache may be used again (Clone, Rollback). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ReadSession
open List
variable {N B X : Type} [DecidableEq N] {v v' : Env N B X} {S : Srv N B X} {w w' : World N B} {s : St N B X}
/-- from chain w to chain w', which share k blocks(any depth); F = the cache carried -/
structure Move (v : Env N B X) (w : World N B) (v' : Env N B X) (w' : World N B) (k : Nat) (F : List (Fact N B X)) : Prop where
  chg : v'.chg = v.chg
  rc : ∀ n t, t < k → (w'.Rd n t → w.Rd n t) ∧ (w.Rc n t → w'.Rc n t)
  sp : ∀ n t y, t < k → w.Sp n t y → w'.Sp n t y
  fork : v'.fork ≤ k
  fell : ∀ n t x, .cred n t x ∈ F → v'.ok (.cred n t x) = true → t < k
  stay : ∀ n t x, .found n t x ∈ F → t < k → v'.ok (.found n t x) = true
/-- hd: Disc's lists named every receipt (rows may be spoilt) -/
inductive Reach (hd : Prop) : Env N B X → World N B → St N B X → Prop
  | restore : ∀ {v w}, World.Ok v w → Reach hd v w {}
  | run : ∀ {v w s v' w' k S z}, Reach hd v w s → Move v w v' w' k s.F → w'.Ok v' → v'.mu = {} → (hd → Srv.Disc v' S w') →
      (z = session v' S s ∨ (∃ ns, z = send v' S ns s) ∨ ∃ n t x, z = lone v' S n t x s) → AllT v' w' z.F → Reach hd v' w' z
theorem Scan.bind {R R' : N → Nat → Prop} (h : ∀ n t, R n t → Scan v w R' n t) {n t} (a : Scan v w R n t) : Scan v w R' n t := by
  induction a with | root a => exact h _ _ a | chg _ b c ih => exact .chg ih b c
theorem Move.scan {k F} (m : Move v w v' w' k F) (ok : w.Ok v) {n t} (a : Scan v w w.Rc n t) (l : t < k) : Scan v' w' w'.Rc n t := by
  induction a with
  | root a => exact .root ((m.rc _ _ l).2 a)
  | chg a b c ih => exact .chg (ih (Nat.lt_trans (ok.sp b (scan_lf ok (fun _ _ => ok.rc) a)).1 l)) (m.sp _ _ _ l b) (m.chg ▸ c)
def DInv (hd : Prop) (w : World N B) (s : St N B X) : Prop := hd → ∀ n t, w.Rd n t → t < s.dc → (n, t) ∈ founds s.F
theorem keeps_disc {hd} (mu : v.mu = {}) (d : hd → S.Disc v w) : Keeps v S 0 (DInv hd w) := by
  have p : ∀ s qs, DInv hd w s → DInv hd w (pass v S qs s) := fun s qs i => by
    unfold DInv; rw [(pass_F mu qs).2.1]; exact fun h n t a b => fm_mono (pass_sub mu qs) (i h n t a b)
  refine ⟨fun s qs i _ => p s qs i, fun _ _ i => i, fun s e i => ?_⟩
  unfold disc; split
  · simp only; split
    · next z =>
      refine fun h n t a (b : _ < max _ _) => if q : t < s.dc then fm_mono (pass_sub mu _) (i h n t a q) else ?_
      obtain ⟨x, m⟩ := d h s.τ n t s.dc a (by omega)
      have f := pass_F (S := S) (s := s) mu fun _ => [.disc s.dc e]
      rw [Nat.div_eq_of_lt_le (k := e) (by omega) (by omega)] at m
      exact mem_founds.2 ⟨x, by show _ ∈ St.F (pass ..); rw [f.1, ← f.2.2.2, z.2.1]; simp [took, m, z.2.2 _ m]⟩
    · exact p _ _ i
  · exact i
theorem load_inv {hd k} (mu : v'.mu = {}) (m : Move v w v' w' k s.F) (ok : w.Ok v) (i : DInv hd w s)
    (c : ∀ n t, (n, t) ∈ creds s.F → Scan v w w.Rc n t) :
    DInv hd w' (load v' s) ∧ ∀ n t, (n, t) ∈ creds (load v' s).F → Scan v' w' w'.Rc n t := by
  have ld := load_F (s := s) mu
  refine ⟨fun h n t a b => ?_, fun n t a => ?_⟩
  · have := m.fork; rw [ld.2.2.2.2.1] at b
    obtain ⟨x, q⟩ := mem_founds.1 (i h n t ((m.rc _ _ (by omega)).1 a) (by omega))
    exact mem_founds.2 ⟨x, ld.2.2.2.1 _ _ _ q (m.stay _ _ _ q (by omega))⟩
  · obtain ⟨x, q⟩ := mem_creds.1 a
    exact m.scan ok (c _ _ (fm_mono ld.1 a)) (m.fell _ _ _ (ld.1 q) (ld.2.1 _ q))
/-- the safety statement over histories: every credit is an own note of the present branch -/
theorem reach_own {hd} (r : Reach hd v w s) : w.Ok v ∧ DInv hd w s ∧ ∀ n t, (n, t) ∈ creds s.F → Scan v w w.Rc n t := by
  induction r with
  | restore ok => exact ⟨ok, fun _ _ _ _ => nofun, nofun⟩
  | @run v w s v' w' k S z _ m ok mu d e T ih =>
    obtain ⟨a, b⟩ := load_inv mu m ih.1 ih.2.1 ih.2.2
    have : DInv hd w' z ∧ Safe v' w' s z := by
      rcases e with rfl | ⟨ns, rfl⟩ | ⟨n, t, x, rfl⟩
      · exact ⟨(keeps_disc mu d).units mu _ a, (session_safe mu ok ..).2 T⟩
      · exact ⟨(keeps_disc mu d).send mu _ a, (send_safe mu ok ..).2 T⟩
      · refine ⟨(keeps_disc mu d).units mu _ ?_, (lone_safe mu ok ..).2 T⟩
        split
        · exact fun h n t p q => .tail _ (a h n t p q)
        · exact a
    exact ⟨ok, this.1, fun n t c => (this.2.cred n t c).2.bind fun _ _ h => h.elim (b _ _) .root⟩
theorem reach_ok {hd} (r : Reach hd v w s) : ∀ f ∈ s.F, v.ok f = true := by
  cases r with
  | restore => nofun
  | run _ _ ok mu _ e =>
    rcases e with rfl | ⟨ns, rfl⟩ | ⟨n, t, x, rfl⟩
    · exact (session_safe mu ok ..).1
    · exact (send_safe mu ok ..).1
    · exact (lone_safe mu ok ..).1
/-- the scan statement over histories. After any lies but omissions of Disc, voids and reorgs, one session on true servers credits all that hangs on
    listed receipts and on late notes handed over, and only own notes; without late notes (Rd = Rc) that is Scan(keys, chain to b). -/
theorem reach_scan {k} (r : Reach True v w s) (m : Move v w v' w' k s.F) (ok : w'.Ok v') (mu : v'.mu = {}) (tr : S.True v' w')
    (T : AllT v' w' (load v' s).F) (n t) :
    (Scan v' w' (fun n t => w'.Rd n t ∨ (n, t) ∈ founds (load v' s).F) n t → (n, t) ∈ creds (session v' S s).F) ∧
    ((n, t) ∈ creds (session v' S s).F → Scan v' w' w'.Rc n t) := by
  obtain ⟨o, i, c⟩ := reach_own r
  obtain ⟨a, b⟩ := load_inv mu m o i c
  rw [(session_scan mu ok tr T).2.1]
  exact ⟨Scan.bind fun n t h => .root (h.elim (fun h => if q : _ ≤ t then .inr (.inr ⟨h, q⟩) else .inl (a trivial n t h (by omega))) .inl),
    Scan.bind fun n t h => h.elim (fun q => let ⟨_, q⟩ := mem_founds.1 q; .root (T _ q)) (·.elim (b _ _) (.root <| ok.rd ·.1))⟩
end LedgerRules.ReadSession
#print axioms LedgerRules.ReadSession.reach_scan
