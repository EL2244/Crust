import MoulinCores.Witness.Engine.Signs.KeysSend

/-! # Second kind on keys: after the message, signers sign as on the ideal steps -/
noncomputable section
namespace MoulinCores.Run.Signs.Keys
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Witness.Run Wire.Outer Wire.Relay SeedEngine Run.Honest Run.Honest.At
open MoulinCores.Honest (second hon)
open Run.Honest.Late (Five refusing reply clerk_call)
open Run.Keyed (Later Home Slotted title padFor sender)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} (L : Later K) {B σ α β : Type} {RB : B → Type} (c : p.Crew)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (H : Bytes → Out) (T : (z : Wire.Table F.rings) → z.Val) (h : (z : K.Port B) → σ → PMF (z.Ans RB × σ)) (key : Key)

/-- The code with `H`, `T` and the function for pads in place of their calls. -/
def plain (m : Keyed.Code B RB L α) : Prog (K.Port B) (Port.Ans RB) α := (plainOn H T m).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)
/-- One move, with the state of a host behind the ports. -/
def step : (x : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) → Home L × σ →
    PMF (Two (fun _ => Out) (Two (Frame.Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) fun _ => Prop) x × Home L × σ) :=
  under h fun x s => plain L H T (match x with | .inl z => (·, s) <$> Frame.hashed z | .inr x => Keyed.turn L ν N key x s)
/-- A move after the message. -/
def onKeys (x : Bytes ⊕ Wire.Move F.rings) (s : Home L × σ) : PMF (Two (fun _ => Out) Wire.Move.Reply x × Home L × σ) :=
  lawWith (step L ν N H T h key) ((lateOn _ _ x).via (lift K)) s
theorem plain_bind (m : Keyed.Code B RB L α) (f : α → Keyed.Code B RB L β) : plain L H T (m >>= f) = plain L H T m >>= fun a => plain L H T (f a) := by
  rw [plain, plainOn_bind, via_bind]; rfl
theorem plain_map (m : Keyed.Code B RB L α) (f : α → β) : plain L H T (f <$> m) = f <$> plain L H T m := by
  rw [plain, plainOn_map, via_map]; rfl
theorem plain_outer (m : Prog (K.Port B) (Port.Ans RB) α) : plain L H T (Keyed.outer L m) = m := by
  rw [plain, Keyed.outer, plainOn_port, via_via]; simp only [via_call]; exact via_self m
theorem step_turn (x s u) : step L ν N H T h key (.inr x) (s, u) =
    (lawWith h (plain L H T (Keyed.turn L ν N key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem onKeys_hash (z s) : onKeys L ν N H T h key (.inl z) s = .pure (H z, s) := by
  rw [onKeys, lateOn, askOn, via_call, lift, ask, lawWith_call]; exact PMF.pure_map ..
theorem onKeys_look (z s) (hz : s.1.desk.Answers z) : onKeys L ν N H T h key (.inr (.hash z)) s = .pure (some (T (.hash z)), s) := by
  rw [onKeys, lateOn, askOn, via_call, lift, ask, lawWith_call]
  simp only [step, under, Keyed.turn, Frame.turnWith, Frame.turn, if_pos hz]
  exact PMF.pure_map ..
theorem law_fixed {Z' : Type} {Y' : Z' → Type} (k : (z : Z') → Keyed.Code B RB L (Y' z)) (G : (z : Z') → Y' z)
    (e : ∀ z, plain L H T (k z) = pure (G z)) (m : Prog Z' Y' α) (u : σ) : lawWith h (plain L H T (m.via k)) u = (fixed G m).map (·, u) := by
  induction m with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw l m ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z m ih =>
    rw [show (Prog.ask z m).via k = k z >>= fun r => (m r).via k from rfl, plain_bind, e]; exact ih _

variable (k : Sym2 p.Party → L.Key) (dg : ℕ → F.Dg) (str : Sets p.Party p.f → (d : F.Dg) → K.streams.long.Out (L.release d))
/-- The pieces of the seeds but that of `C⁺` under a name. -/
def others (d : F.Dg) (U : Sets p.Party p.f) : F.rings.Secrets := if U = C' then 0 else L.pieces d (str U d)
/-- The name of a label, for the last digests `dg`. -/
def nameOf (l : Label) : F.Dg := L.name (title p (fun n => some (dg n)) l)
/-- The tables that hold the pads under the layer keys and the sums of the pieces. -/
def tables : (z : Wire.Table F.rings) → z.Val
  | .hash z => T (.hash z)
  | .pads l => fun a => padFor (m := Id) (L.pad (k a)) a (L.digest (title p (fun n => some (dg n)) l), c) l
  | .secrets a v => let d := nameOf L dg (.release a v); L.pieces d (str C' d) + Keyed.sums c (others L str d)
/-- The points of `C⁺` for a Release. -/
def marksAt (a : Name) (v : View) : F.rings.Marks := Keyed.marks c (others L str (nameOf L dg (.release a v)))
/-- The marks for a call, from the book that it leaves. -/
def marksFor (x : MoulinCores.Call p) (Bk : Book p) : F.rings.Marks := match x with
  | .act n (.release i j) =>
    marksAt L c dg str (n, i) (((fixed (refusing H) (Book.step ∅ N x Bk)).support_nonempty.some.2.releases (n, i) j).getD { msg := [] })
  | _ => Frame.unmarked _
/-- The memory with other marks. -/
def remark (s : F.Home ∅ C') (mk : Name → View → Option F.rings.Marks) : F.Home ∅ C' := { s with desk := { s.desk with marks := mk } }
/-- The signers hold these keys and digests. -/
def Holds (s : Home L) : Prop := ∀ j ∈ p.signers c, (∃ κ, s.keys j = some κ ∧ ∀ i, i ≠ j → κ i = k s(j, i)) ∧
  ∀ n < 3, (s.results j n).map (·.digest) = some (dg n)
/-- The host gives these streams of releases. -/
def Reads (u : σ) : Prop := ∀ j (U : Sets p.Party p.f) d, j ∉ U.1 → lawWith h (K.read j (.inl U) (L.release d)) u = .pure (some (str U d), u)
variable (h₀ : F.rings.Holds) (l₀ : List Bytes) (V : Vault p) (lead : High) (u : σ) in
/-- What ties the memory on keys to a state of the game on messages. -/
structure Tie (s : Home L × σ) (t : State (R := F.rings)) : Prop where
  twin : Twin c 2 none key h₀ l₀ V lead (remark s.1.toHome t.1.marks) t
  marked : ∀ a v m, t.1.marks a v = some m → m = marksAt L c dg str a v
  holds : Holds L c k dg s.1
  still : s.2 = u

variable {L c ν N H T h key k dg str} {h₀ : F.rings.Holds} {l₀ : List Bytes} {V : Vault p} {lead : High} {u : σ}
theorem message (slots : Slotted F.rings) (rd : Reads L h str u) {s : Home L} (hs : Holds L c k dg s) {j} (hj : j ∈ p.signers c) {l : Label}
    (at' : l.attempt = (2, 0)) (kt : l.kit = (0, 0)) (holds ld x y) {mk} (hm : ∀ a w, l = .release a w → mk = marksAt L c dg str a w) :
    let t := title p (fun n => (s.results j n).map (·.digest)) l
    lawWith h (plain L H T (Keyed.send c holds ld x y j l
      (fun i => padFor (m := Keyed.Code B RB L) (fun z => Frame.port (call (R := L.Ans RB) (.inr ((s.keys j).getD (Classical.arbitrary _) i, z)))) s(j, i) (L.digest t, c) l)
      fun U => (·.elim 0 (L.pieces _)) <$> Keyed.outer L (K.read j (.inl U) (L.release (L.name t))))) u =
    (fixed (oracles H (tables L c T k dg str)) (ownSend ∅ C'.1 ⟨c, holds, mk, ld⟩ x y j l)).map (·, u) := by
  intro t
  obtain ⟨⟨κ, hκ, eκ⟩, hd⟩ := hs j hj
  have et : t = title p (fun n => some (dg n)) l := by
    cases l <;> simp only [Label.attempt, Label.kit] at at' kt <;> simp only [t, title, at', hd 2 (by decide)]
    all_goals rw [kt, hd 0 (by decide)]
  let G (z) (u : σ) := lawWith h (plain L H T (call z)) u
  have law {γ : Type} (m : Keyed.Code B RB L γ) : lawWith h (plain L H T m) u = lawWith G m u := by
    rw [plain, plainOn, via_via, lawWith_via]
    congr 1; funext z u
    simp only [G, plain, plainOn, via_call]
  rw [law, et]
  refine send_still slots H (P₀ := others L str (nameOf L dg l)) (v := L.pieces _ (str C' (nameOf L dg l))) (if_pos rfl) c holds ld x y j l mk
    (fun _ => rfl) (fun i hi => ?_) (fun U hU => ?_) fun a w e => ⟨by rw [e]; rfl, by rw [hm a w e, e]; rfl⟩
  · rw [← law, hκ, Option.getD_some, eκ i hi]
    cases l <;> rfl
  · rw [← law, plain_map, plain_outer, lawWith_map, rd j U _ hU, PMF.pure_map, others]
    split_ifs with e
    · subst e; rfl
    · rfl

theorem Joint.known {γ δ : Type} {Rel : γ → δ → Prop} {l : PMF γ} {l' : PMF δ} (J : Joint Rel l l') : Joint (fun a b => a ∈ l.support ∧ Rel a b) l l' :=
  let ⟨μ, a, b, e⟩ := J; ⟨μ, a, b, fun x hx => ⟨a ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩, e x hx⟩⟩

theorem Tie.step (slots : Slotted F.rings) (rd : Reads L h str u) {s t j} (a : Tie L c key k dg str h₀ l₀ V lead u s t) (hj : j ∈ p.signers c) (x : Five p) (named mk) :
    Joint (fun r r' => r.1 = r'.1 ∧ Tie L c key k dg str h₀ l₀ V lead u r.2 r'.2) (onKeys L ν N H T h key (.inr (.call (.act 2 (x.act j)) named mk)) s)
      (onWire H (tables L c T k dg str) C'.1 N key (.inr (.call (.act 2 (x.act j)) named (marksFor L c N H dg str (.act 2 (x.act j)) t.1.book))) t) := by
  obtain ⟨s, u'⟩ := s
  obtain rfl : u' = u := a.still
  set μ := marksFor L c N H dg str (.act 2 (x.act j)) t.1.book with hμ
  have late : Frame.Late (.act 2 (x.act j)) := by cases x <;> trivial
  have ad : s.desk.Admits N (.act 2 (x.act j)) ↔ t.1.Admits N (.act 2 (x.act j)) := by
    have := a.twin.marks.2
    cases x <;> simp only [Five.act, Desk.Admits, ← this] <;> rfl
  rw [onKeys, lateOn, askOn, via_call, lift, ask, lawWith_call, step_turn]
  by_cases z : t.1.Admits N (.act 2 (x.act j))
  swap
  · simp only [Keyed.turn, if_neg (mt (fun x => ad.1 (And.left (And.right x))) z)]
    obtain ⟨W, V', y⟩ := t
    rw [onWire, moves, move_call, if_neg z]
    exact (PMF.pure_map ..).symm ▸ Joint.pure ⟨rfl, a⟩
  obtain ⟨r, Bk, Bk', g, g', near⟩ := a.twin.near.step (H := H) (N := N) hj x
  have keyed : ∀ i, sender (.act 2 (x.act j)) = some i → s.keys i ≠ none := fun i e => by
    obtain rfl : j = i := by cases x <;> cases e <;> rfl
    obtain ⟨κ, e, -⟩ := (a.holds j hj).1
    exact fun z => nomatch e.symm.trans z
  have nx : (fixed (refusing H) (Book.step ∅ N (.act 2 (x.act j)) t.1.book)).support_nonempty.some = (r, Bk') :=
    (PMF.mem_support_pure_iff ..).1 (g'.fixed ▸ Set.Nonempty.some_mem _)
  let s' := remark s.toHome t.1.marks
  let W₁ := s.desk.note (fun _ => default) (Frame.unmarked _) Bk (.act 2 (x.act j)) r
  let W₂ := s'.desk.note (fun _ => default) μ Bk (.act 2 (x.act j)) r
  have both : W₂.1 = { W₁.1 with marks := W₂.1.marks } ∧ W₁.2 = W₂.2 ∧ (∀ a v m, W₂.1.marks a v = some m → m = marksAt L c dg str a v) ∧
      ∀ i l, W₁.2 = some (i, l) → i = j ∧ l.attempt = (2, 0) ∧ l.kit = (0, 0) ∧ ∀ a v, l = .release a v → W₂.1.marks a v ≠ none := by
    cases x <;> rcases r with _ | r <;> simp only [W₁, W₂, s', remark, Five.act, Desk.note]
    case top.some => exact ⟨trivial, trivial, a.marked, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl, nofun⟩⟩
    case opens.some =>
      refine ⟨trivial, trivial, a.marked, fun i l e => ?_⟩
      split at e
      · next n v ph => cases e; exact ⟨rfl, rfl, (near.phase j hj).2 _ _ ph, nofun⟩
      · cases e
    case release.some =>
      have eμ : μ = marksAt L c dg str (2, 0) ((Bk.releases (2, 0) j).getD { msg := [] }) := by
        rw [hμ, near.releases.1]; exact congrArg (fun z : _ × Book p => marksAt L c dg str (2, 0) ((z.2.releases (2, 0) j).getD { msg := [] })) nx
      refine ⟨trivial, trivial, fun a' v m e => ?_, ?_⟩
      · by_cases e₁ : a' = (2, 0)
        · subst e₁
          rw [update_self] at e
          by_cases e₂ : v = (Bk.releases (2, 0) j).getD { msg := [] }
          · subst e₂
            rw [update_self, Option.some.injEq] at e
            cases e₃ : t.1.marks (2, 0) ((Bk.releases (2, 0) j).getD { msg := [] }) with
            | none => rw [← e, e₃, eμ]; rfl
            | some m' => rw [← e, e₃]; exact a.marked _ _ _ e₃
          · exact a.marked _ _ _ ((update_of_ne e₂ ..).symm.trans e)
        · exact a.marked _ _ _ ((congrFun (update_of_ne e₁ ..) v).symm.trans e)
      · rintro _ _ ⟨⟩
        refine ⟨rfl, rfl, ?_, by rintro _ _ ⟨⟩; simp⟩
        cases e : Bk.releases (2, 0) j with
        | none => rfl
        | some v => exact near.releases.2 j v e
    all_goals exact ⟨trivial, trivial, a.marked, nofun⟩
  obtain ⟨b₁, b₂, b₃, b₄⟩ := both
  have plainLaw := onHome_call (K.ports B RB) h N H (tables L c T k dg str) key named μ s' u' (x := .act 2 (x.act j)) ⟨late, by
    have := ad.2 z; cases x <;> exact this⟩ g.fixed
  have tw := Joint.known (a.twin.step (E := K.ports B RB) (g := h) (f := u') (N := N) (H := H) (T := tables L c T k dg str) hj x named μ)
  obtain ⟨lg, e⟩ : ∃ lg, (lawWith h (plain L H T (Keyed.turn L ν N key (.inl (.late (.act 2 (x.act j)) mk)) s)) u').map (fun r => (r.1.1, r.1.2, r.2)) =
      (reply H (tables L c T k dg str) key s' W₂.1 (target Bk W₂.2)).map fun m => ((r, m), ({ s with desk := W₁.1, log := lg } : Home L), u') := by
    simp only [Keyed.turn, if_pos (And.intro late (And.intro (ad.2 z) keyed))]
    rw [plain_bind, lawWith_seq, law_fixed L H T h _ (refusing H) (fun z => by cases z <;> rfl)]
    erw [g.fixed]
    rw [PMF.pure_map, PMF.pure_bind, ← b₂]
    change ∃ lg, PMF.map _ (lawWith h (plain L H T (match target Bk W₁.2 with | some ((j, l), req) => _ | none => _)) u') = _
    rcases e : W₁.2 with _ | ⟨i, l⟩
    · refine ⟨s.log, ?_⟩
      rw [show target Bk none = none from rfl, reply, PMF.pure_map]
      exact PMF.pure_map ..
    obtain ⟨rfl, at', kt, mk'⟩ := b₄ i l e
    obtain ⟨⟨q, q₁, q₂, -⟩, -⟩ := near.shaped.1
    rw [show target Bk (some (i, l)) = some ((i, l), q) by simp [target, at', q₁]]
    refine ⟨title p (fun n => (s.results i n).map (·.digest)) l :: s.log, ?_⟩
    simp only [reply]
    subst q₂
    rw [plain_bind, lawWith_seq]
    erw [message slots rd (s := { s with desk := W₁.1 }) a.holds hj at' kt _ _ _ _ (mk := (W₂.1.setting q l).marks) fun a' w e' => by
      subst e'
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (mk' a' w rfl)
      simp only [Desk.setting, hm, Option.getD_some]
      exact b₃ _ _ _ hm]
    rw [PMF.bind_map, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun _ => PMF.pure_map ..)
  rw [e]
  rw [plainLaw] at tw
  have fin := Joint.map (S := fun (r : _ × Home L × σ) r' => r.1 = r'.1 ∧ Tie L c key k dg str h₀ l₀ V lead u' r.2 r'.2)
    (fun o => (o.1, ({ s with desk := W₁.1, log := lg } : Home L), u')) id (tw.mono fun o o' ⟨m, e₁, e₂⟩ => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      have mk : W₂.1.marks = o'.2.1.marks := e₂.marks.1
      refine ⟨e₁, ?_, mk ▸ b₃, a.holds, rfl⟩
      show Twin c 2 none key h₀ l₀ V lead (remark _ o'.2.1.marks) o'.2
      rw [← mk]
      convert e₂ using 1
      exact congrArg (fun W => ({ s' with desk := W } : F.Home ∅ C')) b₁.symm)
  rwa [PMF.map_comp, PMF.map_id] at fin

end MoulinCores.Run.Signs.Keys
