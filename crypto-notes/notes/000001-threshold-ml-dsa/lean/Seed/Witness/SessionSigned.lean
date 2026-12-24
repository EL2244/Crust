import Seed.Witness.SessionSignedNet
import Seed.Witness.SessionCollide
/-! # The session with real signatures can be played, and it needs the scheme's security -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Real
open Seed.Session.Frame (Safe Book)
section General
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {N B : ℕ} {ε η : ℝ}
  (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (sd : Pr ⊕ P → Ss)
  (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (real : Bool) (z : Draws w Dg Y)
/-- The state and the host of the game on fixed draws. -/
def sAfter (xs : List (SCall w Dg O Rn Sg)) : State w' Dg :=
  xs.foldr (fun x σ => sStep sig (keysOf sig sd) w' z σ x) {}
def sHost (x : SCall w Dg O Rn Sg) (xs : List (SCall w Dg O Rn Sg)) : x.Reply Y Ss × List (SCall w Dg O Rn Sg) :=
  (sReply sig (keysOf sig sd) w' real z (sAfter sig sd w' z xs) sd (said xs)
    ((asked sig (keysOf sig sd) w' z (sAfter sig sd w' z xs) x).map fun r => signWith sig sd r.1 r.2) x, x :: xs)

variable {sig sd w' real z} {proc : F → Pr} {s₀ : Sg} {c₀ : Rn}
theorem relay_runs (x : KCall w Dg) (d : Notes w Dg Sg) (xs) : Runs (sHost sig sd w' real z)
    (relay Y Ss O proc s₀ c₀ x d) xs (ends (sHost sig sd w' real z) (relay Y Ss O proc s₀ c₀ x d) xs) := by
  unfold relay
  split
  · exact Runs.ask (Runs.ret ..)
  · refine Runs.ask ?_
    simp only [ends]
    split_ifs
    · exact Runs.ask (Runs.ret ..)
    · exact Runs.ret ..
  · exact Runs.ask (Runs.ret ..)
  · exact Runs.ask (Runs.ret ..)
  · exact Runs.ask (Runs.ret ..)
  · exact Runs.ret ..
theorem kem_after {u : Call w Dg} (hu : ¬ KCall.Bare (.game u)) (xs) : sAfter sig sd w' z (.kem (.game u) :: xs) =
    step (z.to w') (sAfter sig sd w' z xs) Safe (u.to w') := if_neg hu
theorem kem_host {u : Call w Dg} (hu : ¬ KCall.Bare (.game u)) (xs) : sHost sig sd w' real z (.kem (.game u)) xs =
    (some (answerAt w' real z (sAfter sig sd w' z xs) (.game u)), .kem (.game u) :: xs) := Prod.ext (if_neg hu) rfl
/-- The calls that the log hands on. -/
def Handed : Call w Dg → Prop | .round .. | .fix _ | .hash _ | .vote .. | .testSeed .. => True | _ => False
theorem book_keeps {b : w'.Book} {x : w'.Call} (hx : x matches .vote .. | .testSeed ..) :
    (b.step Safe x).corrupt = b.corrupt ∧ (b.step Safe x).exposed = b.exposed := by
  unfold Book.step
  split_ifs
  · cases x <;> first | exact ⟨rfl, rfl⟩ | cases hx
  · exact ⟨rfl, rfl⟩
/-- Behind the log the game acts as the one with ideal signatures. -/
theorem relay_step (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (ha : w'.attempt = w.attempt) (hp : w'.point = w.point) {d : Notes w Dg Sg} {xs}
    (h : Noted proc c₀ sig sd w' z (sAfter sig sd w' z xs) d) (x : KCall w Dg) :
    let o := ends (sHost sig sd w' real z) (relay Y Ss O proc s₀ c₀ x d) xs
    Noted proc c₀ sig sd w' z (sAfter sig sd w' z o.2) o.1.2 ∧ ∀ u, x = .game u → Handed u →
      sAfter sig sd w' z o.2 = step (z.to w') (sAfter sig sd w' z xs) Safe (u.to w') ∧
        HEq o.1.1 (u.back w' (reply (z.to w') (sAfter sig sd w' z xs) real (sAfter sig sd w' z o.2) (u.to w'))) := by
  set σ := sAfter sig sd w' z xs with hσ
  rcases x with u | _ | _ | _ | _
  rotate_left
  iterate 4 exact ⟨h, nofun⟩
  cases u with
  | round π x =>
    have e := h.out_eq (s₀ := s₀) ok one ha hp (π := π) (x := x)
    simp only [relay, ends, sHost, sReply, asked, ← hσ]
    have e1 : sAfter sig sd w' z (.round π (picked proc d π x) (sigsOf proc s₀ d π x) c₀ :: xs) =
        sStep sig (keysOf sig sd) w' z σ (.round π (picked proc d π x) (sigsOf proc s₀ d π x) c₀) := rfl
    rw [e1]
    refine ⟨?_, ?_⟩
    · rcases e2 : sOut sig (keysOf sig sd) w' z σ π (picked proc d π x) (sigsOf proc s₀ d π x) with _ | ⟨m, y⟩
      · simp only [sStep, e2]
        exact h
      · simp only [sStep, e2]
        exact h.round ha e2
    · rintro _ ⟨⟩ -
      simp only [sStep, e, Call.to, step, reply, Call.back]
      exact ⟨by rcases out (w := w') (z.to w') σ π x with _ | _ <;> rfl, HEq.rfl⟩
  | fix t =>
    have e0 : #{j ∈ p.committee t.s | Posted proc d j (.sid t.s) (.show (z.hash (.root t)))} =
        #{j ∈ p.committee t.s | Signed σ t.s j (.show (z.hash (.root t)))} :=
      congrArg card (filter_congr fun j hj => by rw [h.signed_iff one ha hp, and_iff_right hj])
    have e1 : sAfter sig sd w' z (.kem (.game (.hash (.root t))) :: xs) = σ := kem_after id xs
    have e4 : answerAt w' real z σ (.game (.hash (.root t))) = z.hash (.root t) := rfl
    have e5 : ends (sHost sig sd w' real z) (relay Y Ss O proc s₀ c₀ (.game (.fix t)) d) xs =
        if p.T t.s ≤ #{j ∈ p.committee t.s | Posted proc d j (.sid t.s) (.show (z.hash (.root t)))} then
          (((), d), .fix t (fun j => sigOf proc s₀ d j (.sid t.s) (.show (z.hash (.root t)))) ::
            .kem (.game (.hash (.root t))) :: xs) else (((), d), .kem (.game (.hash (.root t))) :: xs) := by
      rw [relay, ends, kem_host (u := .hash (.root t)) id, ← hσ, e4]
      dsimp only [Option.getD_some]
      split_ifs <;> rfl
    dsimp only
    rw [e5]
    split_ifs with hc
    · have e2 : Certified sig (keysOf sig sd) t (z.hash (.root t)) fun j =>
          sigOf proc s₀ d j (.sid t.s) (.show (z.hash (.root t))) := hc.trans (card_le_card fun j hj => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hj
        obtain ⟨u, hu, eu⟩ := List.mem_map.1 h2.2
        have := (h.named u hu).2 t.s (by rw [eu])
        rw [eu] at this
        refine mem_filter.2 ⟨h1, ?_⟩
        have v := (h.verifies (s₀ := s₀) ok h2).2
        rw [holderAt, if_pos rfl, ← this] at v
        exact v)
      have e3 : sAfter sig sd w' z (.fix t (fun j => sigOf proc s₀ d j (.sid t.s) (.show (z.hash (.root t)))) ::
          .kem (.game (.hash (.root t))) :: xs) = { σ with fixed :=
            (t, #{j ∈ p.committee t.s | p.party t.s j ∈ σ.book.corrupt} ≤ p.f t.s) :: σ.fixed } := by
        rw [← e1]
        exact if_pos e2
      simp only [e3]
      refine ⟨h.same rfl rfl rfl rfl, ?_⟩
      rintro _ ⟨⟩ -
      exact ⟨(if_pos (e0 ▸ hc)).symm, HEq.rfl⟩
    · simp only [e1]
      refine ⟨h, ?_⟩
      rintro _ ⟨⟩ -
      exact ⟨(if_neg (e0 ▸ hc)).symm, HEq.rfl⟩
  | hash a =>
    simp only [relay, ends, kem_host (u := .hash a) id, kem_after (u := .hash a) id, ← hσ]
    refine ⟨by cases a <;> exact h.same rfl rfl rfl rfl, ?_⟩
    rintro _ ⟨⟩ -
    cases a <;> exact ⟨rfl, HEq.rfl⟩
  | vote r v j i c =>
    simp only [relay, ends, kem_host (u := .vote r v j i c) id, kem_after (u := .vote r v j i c) id, ← hσ]
    refine ⟨h.same (book_keeps rfl).1 (book_keeps rfl).2 rfl rfl, ?_⟩
    rintro _ ⟨⟩ -
    exact ⟨rfl, HEq.rfl⟩
  | testSeed r u =>
    simp only [relay, ends, kem_host (u := .testSeed r u) id, kem_after (u := .testSeed r u) id, ← hσ]
    refine ⟨h.same (book_keeps rfl).1 (book_keeps rfl).2 rfl rfl, ?_⟩
    rintro _ ⟨⟩ -
    exact ⟨rfl, HEq.rfl⟩
  | _ => exact ⟨h, by rintro _ ⟨⟩ ⟨⟩⟩

variable (w Dg Y Ss O proc s₀ c₀) (s : S) (M : Finset F) (j : F) (u : U) (d : Ct)
/-- The probe of the game with a real KEM, behind the log that hands on signatures. -/
def signedPlayer : SAdversary w Dg Y Ss O Rn Sg Bool :=
  ((kemPlayer Dg Y w proc s M j u d).serve (relay Y Ss O proc s₀ c₀) []).bind fun r => .ret r.1
variable {w Dg Y Ss O proc s M}
/-- If signatures verify and the KEM never fails, an honest session ends with a final table, a vote and an answered
test. -/
theorem signedPlayer_play (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) (hT : 1 < p.T s) (c : Code w Dg)
    (kem : Kem Sd Cn EK DK Ct K)
    (hk : ∀ sd m, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 = (kem.encaps (kem.keygen sd).1 m).2)
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (real : Bool) :
    sPlay sig real kem (signedPlayer Y w Dg Ss O proc s₀ c₀ s M j u d)
      (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  set w' := withSecrets w y.1.1 (onSeeds kem)
  have hw' : w'.Ok N B ε η := ⟨hw.setup, hw.quorum, hw.point, fun r i j => ⟨fun ρ _ _ e c hc => by
    rw [Frame.dealt, e] at hc
    cases hc
    exact hk _ _, hk _ _⟩, hw.check, hw.streamed, hw.low, hw.sound, hw.slots, hw.flat⟩
  let I (a : Notes w Dg Sg × List (SCall w Dg O Rn Sg)) : Prop :=
    Noted proc c₀ sig y.2 w' y.1.2 (sAfter sig y.2 w' y.1.2 a.2) a.1
  have st := fun x (a : Subtype I) => relay_step (real := real) (s₀ := s₀) ok one (w' := w') rfl rfl a.2 x
  let H (x : KCall w Dg) (a : Subtype I) : x.Reply Y × Subtype I :=
    let o := ends (sHost sig y.2 w' real y.1.2) (relay Y Ss O proc s₀ c₀ x a.1.1) a.1.2
    (o.1.1, ⟨(o.1.2, o.2), (st x a).1⟩)
  have sv : ∀ x : Call w Dg, Handed x → Dig.Serves (α := Bool) H (fun a => sAfter sig y.2 w' y.1.2 a.1.2) Safe real
      (y.1.2.to w') (x.to w') fun k => .ask (.game x) fun a => k (by cases x <;> exact a) := fun x hx a => by
    obtain ⟨e1, e2⟩ := (st (.game x) a).2 x rfl hx
    refine ⟨(H (.game x) a).2, e1, fun _ _ e => Runs.ask ?_⟩
    have e3 : (H (.game x) a).1 = _ := eq_of_heq e2
    rw [e3]
    cases x <;> exact e
  obtain ⟨t, e1, e2⟩ := Dig.probe_runs (w := w') (j := j) (u := u) (d := d) (t0 := ⟨([], []), rfl, rfl, rfl, nofun,
      nofun, fun _ => rfl, nofun⟩) hw' hf ⟨h.proc, h.sub, h.many⟩ hT
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩
    (fun π x => sv (.round π x) trivial) (fun r => sv (.hash (.run r)) trivial) (fun t => sv (.fix t) trivial)
    (fun r => sv (.vote r (p.row u) j 0 d) trivial) (fun r => sv (.testSeed r u) trivial) rfl
  refine ⟨(true, t.1.2), ?_, iff_true_intro ⟨rfl, e2⟩⟩
  have e3 := law_served (sHost sig y.2 w' real y.1.2) (relay Y Ss O proc s₀ c₀) I relay_runs (fun x a => (st x a).1)
    (kemPlayer Dg Y w proc s M j u d) ⟨([], []), rfl, rfl, rfl, nofun, nofun, fun _ => rfl, nofun⟩
  rw [show lawWith _ (kemPlayer Dg Y w proc s M j u d) _ = _ from e1, PMF.pure_map] at e3
  change lawWith (fun x t => .pure (sHost sig y.2 w' real y.1.2 x t)) _ _ = _
  rw [signedPlayer, Tree.lawWith_bind, e3, PMF.pure_bind]
  rfl

variable (Y Ss O Rn s) (δ : Dg)
/-- Hands in a table that nobody signed. -/
def unsigned : SAdversary w Dg Y Ss O Rn Sg Unit := .ask (.fix (stray w s δ) fun _ => s₀) fun _ => .ret ()
variable {Y Ss O Rn} (all : ∀ b v m g, (sig b).verify v m g) (kem : Kem Sd Cn EK DK Ct K)
include all
/-- If every signature verifies, a false table becomes final with nobody corrupt. -/
theorem unsigned_play (h0 : ∀ s, (0 : F) ∉ p.committee s) (hT : p.T s ≤ #(p.committee s)) (real : Bool) :
    sPlay sig real kem (unsigned Y Ss O Rn s₀ s δ) (fun _ _ z σ => FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  refine ⟨_, Runs.ask (Runs.ret ..), iff_true_intro ?_⟩
  have hc : Certified sig (keysOf sig y.2) (stray w s δ) (y.1.2.hash (.root (stray w s δ))) fun _ => s₀ :=
    hT.trans (card_le_card fun j hj => mem_filter.2 ⟨hj, all ..⟩)
  simp only [List.foldr, sStep, if_pos hc]
  exact ⟨stray_false (s := s) (δ := δ) h0 (List.mem_cons.2 (.inl (Prod.ext rfl (by simp)))), trivial⟩
/-- The reduction for a member's long-term key then wins. -/
theorem unsigned_euf {j : F} (hj : j ∈ p.committee s) (real : Bool) :
    (sig (some (.inr (p.party s j)))).euf (toEuf sig real kem (.inr (p.party s j))
      (unsigned Y Ss O Rn s₀ s δ)) = 1 := by
  unfold Sig.euf chance
  refine (congrArg (fun q : PMF Prop => (q True).toReal) (?_ : _ = PMF.pure True)).trans (by simp)
  refine (congrArg _ (funext fun sd => (?_ : _ = PMF.pure True))).trans (PMF.bind_const _ _)
  unfold toEuf
  rw [lawWith_call_seq, PMF.pure_bind]
  unfold forgeOn
  rw [lawWith_sample_seq, PMF.map_bind]
  refine (congrArg _ (funext fun y => (?_ : _ = PMF.pure True))).trans (PMF.bind_const _ _)
  simp only [unsigned, Prog.serve, forger, asked]
  rcases e : List.find? _ (offered _ _ y.1.2 {} (.fix (stray w s δ) fun _ => s₀)) with _ | o
  · exact absurd (List.find?_eq_none.1 e _ (List.mem_map_of_mem (mem_toList.2 hj))) (by simp [all, stray])
  · exact (PMF.pure_map ..).trans (congrArg _ (eq_true ⟨o.2, rfl, all .., List.not_mem_nil⟩))
/-- If every signature verifies, vouch calls one forged until the message has been signed. -/
theorem vouch_play (a : P) (o : O) (c : Rn) (real : Bool) :
    sPlay sig real kem (.ask (.vouch a o s₀) fun b => .ask (.sign a o c) fun _ => .ask (.vouch a o s₀) fun b' =>
      .ret (b, b')) (fun (r : Bool × Bool) _ (_ : Draws _ Dg Y) _ => r = (true, false)) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  refine ⟨_, Runs.ask (Runs.ask (Runs.ask (Runs.ret ..))), iff_true_intro (Prod.ext ?_ ?_)⟩
  · exact decide_eq_true ⟨all .., List.not_mem_nil, notMem_empty _⟩
  · exact decide_eq_false fun h => h.2.1 List.mem_cons_self
end General

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop) (u : U)
/-- A scheme with one key, whose signature is the message. -/
def plainSig (M : Type) : Sig Unit Unit Unit M Unit (Option M) :=
  ⟨fun _ => ((), ()), fun _ m _ => some m, fun _ m g => g = some m⟩
/-- A scheme under which everything verifies. -/
def openSig (M : Type) : Sig Unit Unit Unit M Unit Unit := ⟨fun _ => ((), ()), fun _ _ _ => (), fun _ _ _ => True⟩
/-- Four parties, or three with one missing, run the session on signed posts to a final table, a vote and an answered
test, on every draw. -/
theorem signed_runs {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) (real : Bool) :
    sPlay (fun _ => plainSig _) real (plainKem Key) (signedPlayer (VK := Unit) (Sd := Unit) (Cn := Key) (EK := Unit)
      (Ct := Key) Key (four row keyed) Digest Unit Unit procOf none () () (pts n) 1 u 0)
      (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  obtain ⟨c⟩ := four_code row keyed
  exact signedPlayer_play _ _ _ _ _ (small_ok 1 row keyed) (finds_all row keyed) (team row keyed h3 h4)
    (by change 1 < 3; norm_num) c _ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun π => Prod.ext (by simp [procOf, frame]) (Subsingleton.elim _ _)) real
/-- If every signature verifies, a false table becomes final on every draw with nobody corrupt, and the reduction for
a long-term key wins. -/
theorem needs_signatures (real : Bool) :
    let 𝒜 := unsigned (w := four row keyed) (VK := Unit) (Sd := Unit) (Cn := Key) (EK := Unit) (Ct := Key) Key Unit Unit
      Unit () () (0 : Digest)
    sPlay (fun _ => openSig _) real (plainKem Key) 𝒜 (fun _ _ z σ => FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 ∧
      ∃ a, (openSig _).euf (toEuf (fun _ => openSig _) real (plainKem Key) (.inr a) 𝒜) = 1 :=
  ⟨unsigned_play _ _ _ (fun _ _ _ _ => trivial) _ (small_ok 1 row keyed).zero
    (team row keyed (n := 4) (by norm_num) le_rfl).many real,
    _, unsigned_euf (sig := fun _ => openSig _) _ _ _ (fun _ _ _ _ => trivial) _ (mem_pts 0 (by norm_num)) real⟩
end Seed.Witness.Session
