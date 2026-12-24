import MoulinCores.Witness.Engine.Beside.Controls

/-! # Controls: games whose engine refuses a kind of call beside a corrupt party sign no message -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)

section Given
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {ok : (z : Q) → R z → Prop} {I : α → Prop} {J : β → Prop} {m : Prog Q R α}
variable (G ok I) in
/-- Each call meets `G`, and each result meets `I`, on the answers that meet `ok`. -/
def Given : Prog Q R α → Prop
  | .ret a => I a
  | .draw _ k => ∀ b, Given (k b)
  | .ask z k => G z ∧ ∀ v, ok z v → Given (k v)
theorem given_seq {k : α → Prog Q R β} (h : Given G ok I m) (hk : ∀ a, I a → Given G ok J (k a)) : Given G ok J (m >>= k) := by
  induction m with
  | ret a => exact hk a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact ⟨h.1, fun b o => ih b (h.2 b o)⟩
theorem given_and (h : Given G ok (fun _ => True) m) (l : Common.Leaves I m) : Given G ok I m := by
  induction m with
  | ret a => exact l
  | draw _ f ih => exact fun b => ih b (h b) (l b)
  | ask z f ih => exact ⟨h.1, fun b o => ih b (h.2 b o) (l b)⟩
theorem given_via (m : Prog Q' R' α) {h : (x : Q') → Prog Q R (R' x)} (hh : ∀ x, Given G ok (fun _ => True) (h x)) : Given G ok (fun _ => True) (m.via h) := by
  induction m using Prog.induction_do with
  | hp a => rw [via_pure]; trivial
  | hs γ l k ih => rw [via_bind, via_sample]; exact ih
  | hc x k ih => rw [via_bind, via_call]; exact given_seq (hh x) fun b _ => ih b
theorem given_kept {B : σ → Prop} (m : Prog Q' R' α) {h : (x : Q') → σ → Prog Q R (R' x × σ)} (stay : ∀ x s, B s → Given G ok (fun r => B r.2) (h x s)) {s}
    (hs : B s) : Given G ok (fun r => B r.2) (m.serve h s) := by
  induction m generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b hs
  | ask z f ih => exact given_seq (stay z s hs) fun r hr => ih r.1 hr
variable (G) in
/-- The conditions, beside a further family of calls. -/
def onLeft : Q ⊕ Q' → Prop | .inl z => G z | .inr _ => True
variable (ok) in
def okLeft : (z : Q ⊕ Q') → Two R R' z → Prop | .inl z, v => ok z v | .inr _, _ => True
theorem given_aside (ν : (z : Q') → PMF (R' z)) {m : Prog (Q ⊕ Q') (Two R R') α} (h : Given (onLeft G) (okLeft ok) I m) : Given G ok I (aside ν m) := by
  have one (T) : Given G ok (fun r => I r.1) (m.serve (keeps ν) T) := by
    induction m generalizing T with
    | ret a => exact h
    | draw l f ih => exact fun b => ih b (h b) T
    | ask z f ih =>
      cases z with
      | inl z => exact ⟨h.1, fun b o => ih b (h.2 b o) T⟩
      | inr z =>
        show Given G ok _ (keeps ν (.inr z) T >>= fun r => (f r.1).serve (keeps ν) r.2)
        rw [keeps]
        split
        exacts [ih _ (h.2 _ trivial) T, fun b => ih b (h.2 b trivial) _]
  exact given_seq (one _) fun _ h => h
theorem given_law {U : σ → Prop} {h : (x : Q) → σ → PMF (R x × σ)} (hh : ∀ z s, G z → U s → ∀ r ∈ (h z s).support, ok z r.1 ∧ U r.2)
    (hm : Given G ok I m) {s} (hs : U s) : ∀ r ∈ (lawWith h m s).support, I r.1 := by
  induction m generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hm
  | draw l f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hm b) hs r hr
  | ask z f ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b.1 (hm.2 _ (hh z s hm.1 hs b hb).1) (hh z s hm.1 hs b hb).2 r hr
end Given

/-- The kind of call of the engine that is barred: salts, the reply to Join, or the reply to Verdict. -/
inductive Cut | draw | join | verdict
variable (F C C') in
/-- `mailPorts`, where one kind of call is refused if the corrupt set is not empty. -/
def cutPorts (b : Cut) : Ports F C C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call :=
  { F.mailPorts C C' with
    draw j := if b = .draw ∧ C ≠ ∅ then pure none else (F.mailPorts C C').draw j
    pass
      | .join j n y => if b = .join ∧ C ≠ ∅ then pure .stop else (F.mailPorts C C').pass (.join j n y)
      | .verdict j n y => if b = .verdict ∧ C ≠ ∅ then pure () else (F.mailPorts C C').pass (.verdict j n y)
      | z => (F.mailPorts C C').pass z }
/-- `signing` behind these ports. -/
def cutSigning (b : Cut) (P : F.MailPlayer C C' (Option Sig)) (msg : Bytes) : Prog (F.setting C C').Call (Call.Ans _) Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N (cutPorts F C C' b) key x s) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
/-- With no corrupt party nothing is barred. -/
theorem cut_empty (b : Cut) (P : F.MailPlayer ∅ C' (Option Sig)) (msg : Bytes) : cutSigning N b P msg = signing N P msg := by
  have one : cutPorts F ∅ C' b = F.mailPorts ∅ C' := by
    simp only [cutPorts, ne_eq, not_true, and_false, if_false]
    show _ = ({ F.mailPorts ∅ C' with pass := (F.mailPorts ∅ C').pass } : Ports ..)
    congr 1
    funext z; cases z <;> rfl
  simp only [cutSigning, signing, one]
  rfl

section Engine
variable {G : Setting} [G.Chosen]
/-- The calls that are left. -/
def Cut.Left (b : Cut) : G.Call → Prop
  | .draw _ => b ≠ .draw | .join .. => b ≠ .join | .verdict .. => b ≠ .verdict | _ => True
/-- No result is given. -/
def NoResult : (z : G.Call) → Call.Ans G z → Prop | .result .., v => v = none | _, _ => True
/-- No run has passed, or come as far as the barred call. -/
def Cut.Stuck (b : Cut) (u : G.Real) : Prop := (∀ j n, (u.runs j n).result = none ∧ (b ≠ .verdict → ∀ L, u.runs j n ≠ .live L) ∧
  (b = .draw → ∀ L, u.runs j n ≠ .joining L)) ∧ (b = .draw → ∀ j, u.salt j = none)
theorem put_cases {γ : Type} {P : γ → Prop} {r : G.H → ℕ → γ} {i n b} (h : ∀ j m, P (r j m)) (hb : P b) (j m) : P (Setting.put r i n b j m) := by
  by_cases e : j = i
  · subst e; simp only [Setting.put, update_self, update_apply]; split_ifs; exacts [hb, h ..]
  · rw [Proof.Honest.put_ne _ e]; exact h ..
theorem engine_stuck (X : G.Profile) {b : Cut} (z u) (hz : b.Left z) (h : b.Stuck u) :
    Common.Leaves (fun r => NoResult z r.1 ∧ b.Stuck r.2) (engine X z u) := by
  let P (r : G.Run) := r.result = none ∧ (b ≠ .verdict → ∀ L, r ≠ .live L) ∧ (b = .draw → ∀ L, r ≠ .joining L)
  have stop : P .stopped := ⟨rfl, fun _ _ => nofun, fun _ _ => nofun⟩
  cases z with
  | hash z => exact leaves_then fun _ => ⟨trivial, h⟩
  | fix | store | peek => exact ⟨trivial, h⟩
  | result i n => exact ⟨(h.1 i n).1, h⟩
  | draw i =>
    rw [engine]; split_ifs
    exacts [fun _ => ⟨trivial, h.1, fun c => (hz c).elim⟩, ⟨trivial, h⟩]
  | start i x w =>
    rw [engine]; split
    · exact ⟨trivial, h⟩
    split_ifs with f
    swap
    · exact ⟨trivial, h⟩
    have nd : b ≠ .draw := fun c => nomatch (h.2 c i).symm.trans f.2.1
    exact leaves_then fun _ => ⟨trivial, put_cases (P := P) h.1 ⟨rfl, fun _ _ => nofun, fun c => (nd c).elim⟩, fun c => (nd c).elim⟩
  | join i n y e =>
    rw [engine]; split
    swap
    · exact ⟨trivial, h⟩
    next L hL =>
    have v : b = .verdict := by
      cases b
      exacts [((h.1 i n).2.2 rfl L hL).elim, (hz rfl).elim, rfl]
    split_ifs
    exacts [leaves_then fun _ => ⟨trivial, put_cases (P := P) h.1 ⟨rfl, fun c => (c v).elim, fun _ _ => nofun⟩, h.2⟩, ⟨trivial, put_cases (P := P) h.1 stop, h.2⟩]
  | reply i n y e =>
    rw [engine]; split
    swap
    · exact ⟨trivial, h⟩
    next L hL =>
    have v : b = .verdict := by_contra fun c => (h.1 i n).2.1 c L hL
    split_ifs
    swap
    · exact ⟨trivial, put_cases (P := P) h.1 stop, h.2⟩
    refine leaves_then fun o => ?_
    cases o
    exacts [⟨trivial, put_cases (P := P) h.1 stop, h.2⟩, leaves_then fun _ => ⟨trivial, put_cases (P := P) h.1 ⟨rfl, fun c => (c v).elim, fun _ _ => nofun⟩, h.2⟩]
  | aside i n x y =>
    rw [engine]; split
    swap
    · exact ⟨trivial, h⟩
    next L hL =>
    have v : b = .verdict := by_contra fun c => (h.1 i n).2.1 c L hL
    refine ⟨trivial, put_cases (P := P) h.1 ?_, h.2⟩
    split_ifs
    exacts [⟨rfl, fun c => (c v).elim, fun _ _ => nofun⟩, stop]
  | verdict i n y =>
    rw [engine]; split
    · next L hL => exact ((h.1 i n).2.1 hz L hL).elim
    · exact ⟨trivial, h⟩
end Engine

theorem cut_keeps (hC : C ≠ ∅) (b : Cut) (key x) (s : F.Home C C') (h : Shut s.desk.book) :
    Given (onLeft (onLeft b.Left)) (okLeft (okLeft NoResult)) (fun r => Shut r.2.desk.book) (turn N (cutPorts F C C' b) key x s) := by
  have pt {α : Type} {I : α → Prop} {m : Prog (F.setting C C').Call (Call.Ans _) α} (hm : Given b.Left NoResult I m) :
      Given (onLeft (onLeft b.Left)) (okLeft (okLeft NoResult)) I (port (F := F) m) := by
    induction m with
    | ret a => exact hm
    | draw l f ih => exact fun b => ih b (hm b)
    | ask z f ih => exact ⟨hm.1, fun b o => ih b (hm.2 b o)⟩
  have one (z) (hz : b.Left z) : Given b.Left NoResult (fun _ => True) (call (R := Call.Ans (F.setting C C')) z) := ⟨hz, fun _ _ => trivial⟩
  cases x with
  | hash z => rw [turn]; split_ifs; exacts [⟨trivial, fun _ _ => h⟩, h]
  | key a c =>
    simp only [turn]
    split_ifs <;> try exact h
    all_goals
      refine given_seq (I := fun _ => True) ?_ fun _ _ => h
      induction (univ : Finset (F.Position × Entry)).toList with
      | nil => trivial
      | cons i l ih => exact given_seq (pt (one _ trivial)) fun _ _ => ih
  | draw j =>
    rw [turn]
    split_ifs
    · exact h
    refine given_seq (I := fun _ => True) (pt ?_) fun g _ => by show Shut _; dsimp only; split_ifs <;> exact h
    simp only [cutPorts]
    split_ifs with z
    exacts [trivial, one _ fun c => z ⟨c, hC⟩]
  | engine z =>
    refine given_seq (I := fun _ => True) (pt ?_) fun _ _ => h
    cases z <;> simp only [cutPorts]
    case join => split_ifs with z; exacts [trivial, one _ fun c => z ⟨c, hC⟩]
    case verdict => split_ifs with z; exacts [trivial, one _ fun c => z ⟨c, hC⟩]
    all_goals exact one _ trivial
  | fail j m =>
    show Shut _
    cases e : s.runs j m with
    | none => exact h
    | some n =>
      have := local_same (C := C) N s.toFront n ⟨j, .inr rfl⟩
      exact ⟨this.1.trans h.1, this.2 ▸ h.2⟩
  | start j o =>
    cases o with
    | inr o => exact given_seq (pt (one _ trivial)) fun _ _ => h
    | inl o =>
      rw [turn]
      split_ifs
      swap
      · exact given_seq (pt (one _ trivial)) fun _ _ => h
      split
      · exact h
      next s' e =>
      refine given_seq (I := fun _ => True) (fun _ => trivial) fun y _ => given_seq (pt (one _ trivial)) fun r _ => ?_
      cases r with
      | none => exact h
      | some r =>
        have := local_same (C := C) N (s.list o) (s.number o) ⟨j, .inl rfl⟩
        have l : (s.list o).desk.book.signed = s.desk.book.signed ∧ (s.list o).desk.book.phase = s.desk.book.phase := by
          unfold Front.list; split_ifs <;> exact ⟨rfl, rfl⟩
        unfold Front.join at e
        dsimp only at e
        split_ifs at e
        cases e
        exact ⟨this.1.trans (l.1.trans h.1), (this.2.trans l.2) ▸ h.2⟩
  | collect j m =>
    rw [turn]
    split
    swap
    · exact h
    split_ifs
    swap
    · exact h
    refine given_seq (pt (I := (· = none)) ⟨trivial, fun _ o => o⟩) fun o e => ?_
    subst e
    exact h
  | late x m =>
    rw [turn]
    split_ifs with y
    swap
    · exact h
    refine given_seq (given_and (given_via _ fun z => ?_) (leaves_through (late_shut (C := C) N h y.1) _)) fun ⟨r, B⟩ hB => ?_
    · cases z
      exacts [⟨trivial, fun _ _ => trivial⟩, trivial]
    have e : (s.desk.note (fun _ => default) m B x r).1.book = B := by unfold Desk.note; split <;> rfl
    have k : Shut (s.desk.note (fun _ => default) m B x r).1.book := by rw [e]; exact hB
    dsimp only
    split
    swap
    · exact k
    refine given_seq (given_via _ fun z => ?_) fun _ _ => k
    cases z <;> exact ⟨trivial, fun _ _ => trivial⟩

/-- **Control: the same holds if the engine refuses salts, the reply to Join or the reply to Verdict beside a corrupt party.** -/
theorem cut_fails (X : F.Rules C C') (hC : C.Nonempty) (b : Cut) (P : F.MailPlayer C C' (Option Sig)) (msg : Bytes) :
    (real X.profile).Pr (cutSigning N b P msg) = 0 := by
  have one : Given b.Left NoResult Not (cutSigning N b P msg) := by
    refine given_aside _ (given_aside _ <| given_seq (I := fun _ => True) (fun _ => trivial) fun key _ => given_seq (given_kept (B := fun s : F.Home C C' => Shut s.desk.book) P (fun x s h => ?_)
      ⟨rfl, fun _ _ => rfl⟩) fun ⟨σ, s⟩ h => ?_)
    · cases x
      exacts [⟨trivial, fun _ _ => h⟩, cut_keeps N hC.ne_empty b key _ s h]
    · cases σ with
      | none => exact not_false
      | some σ =>
        refine given_seq (I := fun _ => True) ?_ fun _ _ z => List.not_mem_nil (h.1 ▸ z.2)
        have := given_via (G := onLeft (onLeft b.Left)) (ok := okLeft (okLeft NoResult)) (accepts call 55 key.pub.pk msg σ)
          (h := hashed (F := F) (A := Call.Ans (F.setting C C'))) fun _ => ⟨trivial, fun _ _ => trivial⟩
        simpa only [via_accepts', via_call] using this
  rw [Env.Pr, (PMF.apply_eq_zero_iff _ _).2, ENNReal.toReal_zero]
  intro z
  obtain ⟨s, hs, z⟩ := (PMF.mem_support_bind_iff ..).1 z
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 z
  refine given_law (U := fun u => b.Stuck u.1) (fun z u hz hu r hr => ?_) one ?_ r hr (e ▸ trivial)
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact leaves_law (engine_stuck X.profile z u.1 hz hu) _ _ x hx
  · obtain ⟨t, -, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
    obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    exact ⟨fun _ _ => ⟨rfl, fun _ _ => nofun, fun _ _ => nofun⟩, fun _ _ => rfl⟩

end MoulinCores.Run.Mixed
