import LedgerRules.PrivacyPairs
/-! A broken variant that clause (B) catches: a proof made on a host that was just restored cannot be lifted. The coalition tries a lift and learns which disk the host loaded. -/
set_option maxRecDepth 100000
namespace LedgerRules.SettingsPrivacy.Pairs
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Sort LedgerRules.Priv.TallyMatch
def up {F X O : Type} (b : Bool) (l : List (Step F X O)) : List (Step F (X × Bool) O) := l.map fun | .own f x => .own f (x, b) | .via a l => .via a l
/-- the disk remembers a plan; a witness remembers whether its prover's disk did; Post fails if it did not -/
@[reducible] def stuck {W : Type} (c : Core W) : Core W :=
  { c with
    Wit := c.Wit × Bool, Disk := c.Disk × Bool, disk0 := (c.disk0, false)
    docWit := fun x => .cons (.n x.2.toNat) (c.docWit x.1), docDisk := fun d => .cons (.n d.2.toNat) (c.docDisk d.1)
    part := fun k d ch q co => (c.part k d.1 ch q co).map fun r => (r.1, r.2.1, r.2.2, true)
    prove := fun k d ch p ss hs fee dp co => (c.prove k d.1 ch p ss hs fee dp co).map fun r => (r.1, up d.2 r.2.1, r.2.2, d.2)
    post := fun a l => if l.all (·.2.2) then (c.post a (l.map fun y => (y.1, y.2.1))).map fun y => (y.1, y.2, true) else none
    R := fun f x => c.R f x.1, store := fun ch => up true (c.store ch), moves := fun b look => c.moves b fun f => (look f).map (·.1)
    accept := fun k d ch b x => let r := c.accept k d.1 ch b x; (r.1, r.2, d.2)
    ask := fun k d ch x pol e co => (c.ask k d.1 ch x pol e co).map fun r => (r.1, r.2, d.2)
    absorb := fun k d ch fs => (c.absorb k d.1 ch fs, d.2)
    serve := fun ch q co => (up true (c.serve ch q co).1, (c.serve ch q co).2)
    agg := fun ch op ks co => (c.agg ch op ks co).map fun r => (r.1, up true r.2) }
def Stuck (D : Design) : Design := fun W _ o => stuck (D W o)
/-- clause (B) of PrivAt alone -/
def ClauseB (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop := ∀ (p q : Play D a C),
  p.good mde P = true → q.good mde P = true → LeakEq (L C p.x) (L C q.x) →
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv a C p.lt) p.w = true →
    m1.formed (symEnv a C q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv a C p.lt) p.w m0).isSome = (step (symEnv a C q.lt) q.w m1).isSome
theorem ClauseB.of {D mde P L a C} (h : PrivAt D mde P L a C) : ClauseB D mde P L a C := fun p q x y l => (h p q x y l).2
section
variable {c : Core Term}
/-- a deposit is proved on disk d and sent; an empty block follows -/
def onDisk (d : Nat) : List (Move c) := (deposit 0 0 0).take 3 ++ [.prove 0 d 0 1 0 [], .send 0 [.pool], .mine 0 []]
def tryLift (w : World c) : Move c := (do let y ← c.agg (← w.nodes[1]?).chain (.lift 0) [(← w.pack? 0).pack] fun _ => .adv 0; pure (Move.offer y.1 y.2)).getD .nop
variable (c) in
def probe (B : List Ev → Bool) (L : Leak) : Bool := let E := symEnv accts [.pool]
  (run E (World.start c) (onDisk 0)).any fun w => (run E (World.start c) (onDisk 1)).any fun v => let m := tryLift v
    [w, v].all (fun u => fair .fresh u && fair .any u && !taped u && B u.ev.reverse && m.formed E u) && L [.pool] w.ev.reverse == L [.pool] v.ev.reverse &&
    w.view == v.view && (m.input.words ++ m.input.words).all Term.wf && (step E w m).isNone && (step E v m).isSome
end
theorem stuck_lost (mde) : ¬ ClauseB (Stuck (V s)) mde (cut (inPool g)) (leakK g) accts [.pool] := fun k => by
  have h : probe (stuck (cV srt rel)) (cut (inPool g)) (leakK g) = true := by decide +kernel
  obtain ⟨l⟩ := law; rw [srt, rel, Fast.srt_eq, Fast.Rs_eq o s.par H l] at h
  replace h : probe (Stuck (V s) Term symOps) (cut (inPool g)) (leakK g) = true := h
  simp only [probe] at h
  obtain ⟨w, a, h⟩ := (Option.any_eq_true ..).1 h; obtain ⟨v, b, h⟩ := (Option.any_eq_true ..).1 h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨x, y⟩, e⟩, t⟩, wf⟩, n⟩, z⟩ := h
  have := k ⟨_, TakenNotions.ord, _, w, a⟩ ⟨_, TakenNotions.ord, _, v, b⟩
    (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde; exact x.1.1.1.1; exact x.1.1.1.2, x.1.1.2⟩, rfl⟩, Bool.and_eq_true_iff.2 x.1.2⟩)
    (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde; exact y.1.1.1.1; exact y.1.1.1.2, y.1.1.2⟩, rfl⟩, Bool.and_eq_true_iff.2 y.1.2⟩)
    (by show LeakEq (leakK g _ w.ev.reverse) (leakK g _ v.ev.reverse); rw [e]; exact Obs.Iso.refl _) _ _ wf x.2 y.2 (by simp only [Play.seen, t]; exact oeq_refl)
  rw [Option.isNone_iff_eq_none] at n
  exact absurd (this.trans z) (by erw [n]; nofun)
end LedgerRules.SettingsPrivacy.Pairs
#print axioms LedgerRules.SettingsPrivacy.Pairs.stuck_lost
