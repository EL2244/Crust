import Nunatak.Engine.Keygen.Witness.Signed
import Nunatak.Engine.Keygen.Statement.Signed.Order
/-! # A pass on an older signed message, under a constant digest -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed.Witness
open Classical Function Common Nunatak.Protocol Honest
open Keygen.Control (Steps Fine start fine_start result_map mean_update)
open Wire (pairUp)
open Wire.Witness (wired Ready wired_left leads)
open Bind (Sent helloOf OProg Draws draws started blank act got digestOf nextRun noteAfter hears third_facts peer_of)
open Bind.Witness (sentBy sentBy_at Wired Early Walks result_act result_got pair_inbox first_at)
open Nunatak.Whole (leaves_all leaves_bind leaves_map leaves_mono leaves_via leaves_serve)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb α : Type} {L : ℕ}

section
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (ik : Γ.PK)
/-- Gives party `i` of run `k` its next input. -/
def giveAt (k : ℕ) (i : Party) (msg : Option (Said κ × Γ.Sig)) (z : Last G κ Γ) :
    Adversary G κ Γ Yb (Sent G κ × Option (Str64 × Option Γ.Sig)) :=
  (·.getD (fun _ => none, none)) <$> asks (.deliver k i (((z c).1 i).bind Sum.getLeft?)
    (helloOf (((z (third i c)).1 i).bind Sum.getLeft?)) ik (((z i).2.map Prod.fst).getD 0) msg
    fun j => ((z j).1 i).bind Sum.getRight?)
end
variable {c : Party} {code : Party → Said κ → Bytes} {C : Wire.Code G L} {nm : Str64 → Bytes → Str64}
  {Mac : Str32 → Bytes → Wire.Tag} {w : Setup G κ (Yb × Wire.Link L)} {dg : Digest G κ Γ} {pk : Party → Γ.PK}
  {sg : Party → Bytes → Option Γ.Sig} {ik : Γ.PK} {D : Str64} [Fintype Yb] [Nonempty Yb]
theorem result_giveAt (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D)
    {n : ℕ} {src} (hn : n < 10) {S S' : Stand G κ} {z : Last G κ Γ} (wire : Wired C nm Mac w n S (bare z)) (f : Fine w n S)
    (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (ea : Early w n S) {i : Party} (hi : i ≠ c) {r} {s : Runs G κ Γ Yb L} {k : ℕ} (es : s[k]? = some r)
    (h : Inst w D src n S r i) {msg} (chk : n = 2 → (z i).2.map Prod.fst = some D ∧ (∃ σ, msg = some ((D, w.cts (third i c)), σ) ∧
      Γ.verify (pk (third i c)) (code (third i c) (D, w.cts (third i c))) σ = pure True) ∧
      source c s (third i c) (D, w.cts (third i c)) = src) :
    ∃ r', result w.g ((giveAt c ik k i msg z).serve (hostAt c code C nm Mac w.F w.expandA dg pk sg) s) =
        some ((sentBy C nm Mac w c n S' i, if n = 1 then some (D, sg i (code i (D, w.cts i))) else none), s.set k r') ∧
      Inst w D src (n + 1) S' r' i ∧ r'.note.opened = r.note.opened ∧ r'.note.forged c = r.note.forged c ∧
      (∀ j ≠ i, r'.note.own j = r.note.own j) ∧ ∀ j ≠ i, ∀ (w' : Setup G κ (Yb × Wire.Link L)) a m T, Inst w' D a m T r j → Inst w' D a m T r' j := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  have st : (r.run.party i).stage = n := by rw [h.party, (f i).1]
  have live : ¬ (i = c ∨ (r.run.party i).done) := by
    rw [PState.done, st, h.party, (f i).2.1]; simp [hi]; omega
  have ok : n = 2 → Ok c code pk r i (((z i).2.map Prod.fst).getD 0) msg := fun l => by
    obtain ⟨x, ⟨σ, rfl, y⟩, -⟩ := chk l
    exact ⟨st.trans l, by rw [x]; exact ⟨(h.heard l.ge).2.1, rfl, by rw [y]; trivial⟩⟩
  have no : n ≠ 2 → ¬ Ok c code pk r i (((z i).2.map Prod.fst).getD 0) msg := fun l x => l (st.symm.trans x.1)
  have m := result_moves wire f hself rd e ea hi h fun l => ⟨ok l, let ⟨_, ⟨σ, x, _⟩, _⟩ := chk l; ⟨σ, x⟩⟩
  have or : origin c code pk s r i (((z i).2.map Prod.fst).getD 0) msg = if n = 2 then src else none := by
    unfold origin
    by_cases l : n = 2
    · obtain ⟨-, ⟨σ, rfl, -⟩, y⟩ := chk l
      rw [if_pos (ok l), if_pos l]; exact y
    · rw [if_neg (no l), if_neg l]
  have ck : n = 2 → src ≠ none → Bind.Checks c (s.map Run.base) r.base i (((z i).2.map Prod.fst).getD 0) src := fun l ne => by
    obtain ⟨x, -, y⟩ := chk l
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ne
    rw [ha] at y ⊢
    obtain ⟨la, t, -⟩ := List.findIdx?_eq_some_iff_getElem.1 y
    obtain ⟨g, hg, t⟩ := Option.bind_eq_some_iff.1 (of_decide_eq_true t)
    obtain ⟨_, -, t⟩ := Option.map_eq_some_iff.1 t
    rw [x]
    refine ⟨(h.heard l.ge).2.1, ?_⟩
    simp only [Bind.named, Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem la, Option.map_some]
    exact hg.trans (congrArg some (Prod.mk.inj t).1)
  have ms : n = 2 → msg.isSome := fun l => by obtain ⟨-, ⟨σ, rfl, -⟩, -⟩ := chk l; rfl
  have pe : n = 1 → ((z c).1 i).bind Sum.getLeft? = some (.hello (w.hello c)) ∧
      helloOf (((z (third i c)).1 i).bind Sum.getLeft?) = some (w.hello (third i c)) := fun l => by
    have w₁ : (z c).1 i = _ := wire i c hi.symm
    have w₂ : (z (third i c)).1 i = _ := wire i _ n₂
    rw [w₁, w₂, wired_left (rd.1 (by omega) _ i), wired_left (rd.1 (by omega) _ i), (ea.2.2.1 l).2, first_at n₂, first_at hi.symm]
    exact ⟨rfl, rfl⟩
  rw [giveAt]
  generalize ((z c).1 i).bind Sum.getLeft? = bad at m pe ⊢
  generalize helloOf (((z (third i c)).1 i).bind Sum.getLeft?) = peer at m pe ⊢
  generalize ((z i).2.map Prod.fst).getD 0 = d at m ok no or ck ⊢
  have he : n = 1 → hears c i bad peer r.note.toNote = w.hello := fun l => funext fun j => by
    unfold hears
    split_ifs with x y
    · rw [h.own l.ge, x]; rfl
    · rw [(pe l).1, y]; rfl
    · rw [(pe l).2, peer_of i j c hi y x]; rfl
  have dig : result w.g (digestOf c (dg (false, update pk c ik)) i bad peer (some (sentBy C nm Mac w c n S' i)) n r.note.toNote) =
      some (if n = 1 then some D else none) := by
    unfold digestOf
    by_cases l : n = 1
    · rw [if_pos ⟨l, rfl⟩, if_pos l, result_map, he l, h.roles, hD]; rfl
    · rw [if_neg fun x => l x.1, if_neg l]; rfl
  have ea' := ea.next e
  let y : Option (Sent G κ) × Option (Outbox G κ × PState G κ) := (some (sentBy C nm Mac w c n S' i), some (S'.2 i, S'.1 i))
  let r' := (ends c code pk sg s r i bad peer ik d msg y (if n = 1 then some D else none)).2
  have now : Inst w D src (n + 1) S' r' i := by
    have se : 2 ≤ n → (r.run.after i n (some (S'.2 i, S'.1 i))).sent 1 i = w.second i := fun l =>
      (congrFun (update_of_ne (by omega) _ _) i).trans (h.heard l).2.2
    have fo : ((if Ok c code pk r i d msg ∧ (if n = 2 then src else none) = none then update r.note.forged i msg
        else r.note.forged) i).isSome ↔ 3 ≤ n + 1 ∧ src = none := by
      by_cases l : n = 2
      · rw [if_pos l]
        by_cases x : src = none
        · rw [if_pos ⟨ok l, x⟩, update_self]; exact ⟨fun _ => ⟨by omega, x⟩, fun _ => ms l⟩
        · rw [if_neg fun t => x t.2, h.forged]; exact ⟨fun t => absurd t.2 x, fun t => absurd t.2 x⟩
      · rw [if_neg fun t => no l t.1, h.forged]; exact and_congr_left' (by omega)
    simp only [r', ends, or, nextRun, noteAfter, Run.base, st, y] at fo ⊢
    by_cases x : n = 1
    · subst x
      refine ⟨h.coins, update_self .., h.roles, fun _ => h.own le_rfl, by omega,
        fun _ => ⟨(update_self ..).trans (he rfl), update_self .., ?_⟩, h.passed, fo, h.home⟩
      simp only [Run.after, update_self, ea'.2.2.2 rfl]
    by_cases x' : n = 0
    · subst x'
      refine ⟨h.coins, update_self .., h.roles, fun _ => (update_self ..).trans ?_, fun _ => h.blank (by omega), by omega, h.passed, fo,
        h.home⟩
      rw [Option.bind_some, sentBy_at hi hi, (ea'.2.2.1 rfl).2, first_at hi]; rfl
    rw [if_neg x, if_neg x']
    have l : 2 ≤ n := by omega
    by_cases v : n = 2 ∧ Bind.Checks c (s.map Run.base) ⟨r.run, r.note.toNote⟩ i d (if n = 2 then src else none)
    · rw [if_pos v]
      obtain ⟨rfl, -⟩ := v
      exact ⟨h.coins, update_self .., h.roles, fun _ => h.own (by omega), by omega,
        fun _ => ⟨(h.heard l).1, (h.heard l).2.1, se l⟩, update_self .., fo, h.home⟩
    · rw [if_neg v]
      refine ⟨h.coins, update_self .., h.roles, fun _ => h.own (by omega), by omega,
        fun _ => ⟨(h.heard l).1, (h.heard l).2.1, se l⟩, h.passed.trans ?_, fo, h.home⟩
      rw [if_pos (by omega : 3 ≤ n + 1)]
      split
      · rfl
      · obtain rfl : n = 2 := by omega
        exact by_contra fun t => v ⟨rfl, ck rfl (Ne.symm t)⟩
  refine ⟨r', ?_, now, ?_, ?_, fun j hj => (Bind.noteAfter_ne c bad peer _ y.1 hj _ _ _ _).1,
    fun j hj w' a m T t => ?_⟩
  · simp only [serve_map, asks, outerCall, serve_call, host_deliver c code C nm Mac w.F w.expandA dg pk sg s r i bad peer ik d msg _ hv
      (k := k) es live, result_map, result_seq, m, st, dig, Option.bind_some, Option.map_some]
    refine congrArg (fun o => some ((_, o), s.set k r')) ?_
    by_cases l : n = 1
    · have := now.said hi (by omega)
      simp only [if_pos l, Option.map_some, st]
      exact congrArg (fun o => some (D, Option.bind o fun v => sg i (code i v))) (by simpa only [r', ends, Run.base, if_pos l, st] using this)
    · simp only [if_neg l, Option.map_none]
  · simp only [r', ends, nextRun, noteAfter]
    split_ifs <;> rfl
  · simp only [r', ends]
    split
    exacts [update_of_ne hi.symm .., rfl]
  · obtain ⟨a₁, -, a₃, a₄, a₅⟩ := Bind.noteAfter_ne c bad peer (origin c code pk s r i d msg) y.1 hj
      (r.run.party i).stage (Bind.Checks c (s.map Run.base) r.base i d (origin c code pk s r i d msg)) r.note.toNote
      (if n = 1 then some D else none)
    have se : (r.run.after i (r.run.party i).stage y.2).sent 1 j = r.run.sent 1 j := by
      simp only [Run.after, y]
      by_cases l : 1 = (r.run.party i).stage
      · rw [← l, update_self, update_of_ne hj]
      · rw [update_of_ne l]
    have fo : r'.note.forged j = r.note.forged j := by
      simp only [r', ends]
      split
      exacts [update_of_ne hj .., rfl]
    refine ⟨t.coins, (update_of_ne hj _ _).trans t.party, Eq.trans ?_ t.roles, fun l => a₁.trans (t.own l),
      fun l => a₄.trans (t.blank l), fun l => ⟨a₃.trans (t.heard l).1, a₄.trans (t.heard l).2.1, se.trans (t.heard l).2.2⟩,
      a₅.trans t.passed, fo ▸ t.forged, t.home⟩
    simp only [r', ends, nextRun, noteAfter]
    split_ifs <;> rfl

variable (c code C nm Mac pk sg dg) in
/-- The traced host, with signatures by a fixed function. -/
def tracedAt (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (x : Call G κ ⊕ Ask G κ Γ Yb)
    (u : Runs G κ Γ Yb L × List (List (Bind.Note κ))) :
    OProg G κ (Two Call.Reply Ask.Reply x × Runs G κ Γ Yb L × List (List (Bind.Note κ))) :=
  (traced c code C nm Mac F expandA dg pk x u).via (answers sg)
theorem tracedAt_eq (F expandA x u) : tracedAt (Yb := Yb) c code C nm Mac dg pk sg F expandA x u =
    (fun y => (y.1, y.2, bases (u.1.map Run.note) :: u.2)) <$> hostAt c code C nm Mac F expandA dg pk sg x u.1 := by
  rw [tracedAt, traced, via_map]; rfl
theorem lift {β : Type} (p : Adversary G κ Γ Yb β) {g F expandA} : ∀ s past a s',
    result g (p.serve (hostAt c code C nm Mac F expandA dg pk sg) s) = some (a, s') →
    ∃ past', result g (p.serve (tracedAt c code C nm Mac dg pk sg F expandA) (s, past)) = some (a, s', past') ∧ ∀ M ∈ past, M ∈ past' := by
  induction p with
  | ret b => intro s past a s' e; cases e; exact ⟨past, rfl, fun _ => id⟩
  | draw l k ih => intro s past a s' e; cases e
  | ask x k ih =>
    intro s past a s' e
    obtain ⟨r, er, e₂⟩ := Option.bind_eq_some_iff.1 ((result_seq g _ _).symm.trans e)
    obtain ⟨past', f, m⟩ := ih r.1 r.2 (bases (s.map Run.note) :: past) a s' e₂
    refine ⟨past', (result_seq g _ _).trans ?_, fun M h => m M (List.mem_cons_of_mem _ h)⟩
    rw [tracedAt_eq, result_map, er]; exact f
variable (c C nm Mac ik) in
/-- Rounds 0 and 1 against honest party i of run 0 alone, with the adversary in both other places. -/
def alone (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (i : Party) (ρ : Roles) (f : Party → Str32)
    (cs : Party → Party → κ.Coins) : Adversary G κ Γ Yb (Sent G κ × Option (Str64 × Option Γ.Sig)) := do
  let z₀ : Last G κ Γ := fun _ => (fun _ => none, none)
  let a ← giveAt c ik 0 i none z₀
  let x ← plays C nm Mac F expandA c (cs c) (.init c ρ (f c)) z₀
  let y ← plays C nm Mac F expandA (third i c) (cs (third i c)) (.init (third i c) ρ (f (third i c))) z₀
  giveAt c ik 0 i none fun j => if j = c then (x.2, none) else if j = i then a else (y.2, none)
theorem alone_runs (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hw : w.Good) {i : Party} (hi : i ≠ c) {src r}
    (hD : result w.g (dg (false, update pk c ik) w.roles w.hello) = some D) (h : Inst (Γ := Γ) w D src 0 (start w) r i) :
    ∃ S r', result w.g ((alone c C nm Mac ik w.F w.expandA i w.roles w.fresh w.coins).serve
      (hostAt c code C nm Mac w.F w.expandA dg pk sg) [r]) = some ((sentBy C nm Mac w c 1 S i, some (D, sg i (code i (D, w.cts i)))), [r']) ∧
      Inst w D src 2 S r' i ∧ Fine w 2 S ∧ Ready w 2 S ∧ Early w 2 S ∧ r'.note.opened = r.note.opened ∧
      (∀ j ≠ i, r'.note.own j = r.note.own j) ∧ ∀ (w' : Setup G κ (Yb × Wire.Link L)), ∀ j ≠ i, ∀ a m T, Inst w' D a m T r j → Inst w' D a m T r' j := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain ⟨hself, rd, S₁, e₁, f₁, hself₁, rd₁, S₂, e₂, f₂, -, rd₂, -⟩ := Bind.Witness.walks_of_leads (leads hw)
  let z₀ : Last G κ Γ := fun _ => (fun _ => none, none)
  have wire₀ : Wired C nm Mac w 0 (start w) (bare z₀) := fun _ _ _ => rfl
  have ea₀ : Early w 0 (start w) := Bind.Witness.early_start
  have ne (p : Party) : p ≠ p + 1 := (by decide : ∀ p : Party, p ≠ p + 1) p
  let z₁ : Last G κ Γ := fun j => if j = c then (sentBy C nm Mac w (c + 1) 0 S₁ c, none)
    else if j = i then (sentBy C nm Mac w c 0 S₁ i, none) else (sentBy C nm Mac w (third i c + 1) 0 S₁ (third i c), none)
  have wire₁ : Wired C nm Mac w 1 S₁ (bare z₁) := fun p j hj => by
    dsimp only [bare, z₁]
    split_ifs with a b
    · subst a; exact sentBy_at (ne _) hj _ _
    · subst b; exact sentBy_at hi hj _ _
    · obtain rfl := peer_of i j c hi a b
      exact sentBy_at (ne _) hj _ _
  obtain ⟨r₁, d₁, j₁, o₁, -, q₁, k₁⟩ := result_giveAt (code := code) (sg := sg) (msg := none) hv hD (by omega) wire₀ fine_start hself rd e₁ ea₀ hi
    (s := [r]) (k := 0) rfl h nofun
  obtain ⟨r₂, d₂, j₂, o₂, -, q₂, k₂⟩ := result_giveAt (code := code) (sg := sg) (msg := none) hv hD (by omega) wire₁ f₁ hself₁ rd₁ e₂ (ea₀.next e₁) hi
    (s := [r₁]) (k := 0) rfl j₁ nofun
  have p₁ := result_plays (c := c) (code := code) (dg := dg) (pk := pk) (sg := sg) wire₀ fine_start hself rd e₁ c [r₁]
  have p₂ := result_plays (c := c) (code := code) (dg := dg) (pk := pk) (sg := sg) wire₀ fine_start hself rd e₁ (third i c) [r₁]
  refine ⟨S₂, r₂, ?_, j₂, f₂, rd₂, (ea₀.next e₁).next e₂, o₂.trans o₁, fun j h => (q₂ j h).trans (q₁ j h), fun _ j hj a m T t => ?_⟩
  · rw [alone, serve_seq, result_seq]
    erw [d₁]
    rw [Option.bind_some, serve_seq, result_seq]
    erw [p₁]
    rw [Option.bind_some, serve_seq, result_seq]
    erw [p₂]
    rw [Option.bind_some]
    exact d₂
  · exact k₂ j hj _ _ _ _ (k₁ j hj _ _ _ _ t)
variable (c C nm Mac ik) in
/-- Party c+2 answers round 1 alone and signs. Then party c+1 speaks, answers round 1 alone, and is given that signed message. -/
def replayer (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (ρ : Roles) (f f' : Party → Str32)
    (cs cs' : Party → Party → κ.Coins) : Adversary G κ Γ Yb Unit := do
  let z ← (do
    let a ← alone c C nm Mac ik F expandA (c + 2) ρ f' cs'
    let _ ← asks (.key (c + 1))
    let b ← alone c C nm Mac ik F expandA (c + 1) ρ f cs
    pure fun j => if j = c + 1 then b else a : Adversary G κ Γ Yb (Last G κ Γ))
  let _ ← giveAt c ik 0 (c + 1) (signedBy z (c + 2) (c + 1)) z
  pure ()
/-- Under a constant digest, the check passes on the older signed message, on every path. -/
theorem replay_passes (hv : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (hs : Valid c pk sg) (f' : Party → Str32) (cs' : Party → Party → κ.Coins)
    (hw : w.Good) (hw' : Setup.Good { w with fresh := f', coins := cs' }) {v : Draws κ}
    (h₁ : v.1 (c + 1) = w.fresh (c + 1) ∧ v.2.1 (c + 1) = w.coins (c + 1)) (h₂ : v.1 (c + 2) = f' (c + 2) ∧ v.2.1 (c + 2) = cs' (c + 2)) :
    ∀ y ∈ (fixed w.g ((replayer c C nm Mac ik w.F w.expandA w.roles w.fresh f' w.coins cs').serve
      (tracedAt c code C nm Mac (fun _ => Bind.byFunction fun _ _ => D) pk sg w.F w.expandA) ([fresh w.roles v], []))).support,
      Bind.Replayed c y.2.2 (bases (y.2.1.map Run.note)) := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  let w' : Setup G κ (Yb × Wire.Link L) := { w with fresh := f', coins := cs' }
  let dg : Digest G κ Γ := fun _ => Bind.byFunction fun _ _ => D
  obtain ⟨S', r₂, e₁, j₂, -, rd', ea', o₂, q₂, k₂⟩ := alone_runs (w := w') (dg := dg) (D := D) (code := code) (C := C) (nm := nm) (Mac := Mac)
    (pk := pk) (sg := sg) (ik := ik) hv hw' h2 rfl (inst_start (w := w') (v := v) h₂ none)
  obtain ⟨S, r₄, e₂, j₄, f, -, -, -, -, k₄⟩ := alone_runs (w := w) (dg := dg) (D := D) (code := code) (C := C) (nm := nm) (Mac := Mac)
    (pk := pk) (sg := sg) (ik := ik) hv hw h1 rfl (k₂ w _ h21.symm _ _ _ (inst_start (w := w) (v := v) h₁ none))
  have j₅ := k₄ w' _ h21 _ _ _ j₂
  obtain ⟨p₁, l₁, -⟩ := lift _ _ [] _ _ e₁
  obtain ⟨p₂, l₂, m₂⟩ := lift _ _ (bases ([r₂].map Run.note) :: p₁) _ _ e₂
  have key : result w.g ((asks (.key (c + 1)) : Adversary G κ Γ Yb _).serve (tracedAt c code C nm Mac dg pk sg w.F w.expandA) ([r₂], p₁)) =
      some (some (pk (c + 1)), [r₂], bases ([r₂].map Run.note) :: p₁) := by
    simp only [asks, outerCall, serve_call, tracedAt_eq, hostAt, host, if_neg h1]; rfl
  obtain ⟨σ, sσ, vσ⟩ := hs (c + 2) h2 (code (c + 2) (D, w'.cts (c + 2)))
  let z : Last G κ Γ := fun j => if j = c + 1 then (sentBy C nm Mac w c 1 S (c + 1), some (D, sg (c + 1) (code (c + 1) (D, w.cts (c + 1)))))
    else (sentBy C nm Mac w' c 1 S' (c + 2), some (D, sg (c + 2) (code (c + 2) (D, w'.cts (c + 2)))))
  have sb : signedBy z (c + 2) (c + 1) = some ((D, w'.cts (c + 2)), σ) := by
    simp only [signedBy, z, if_neg h21, sσ, Option.bind_some]
    rw [sentBy_at h2 h21, wired_left (rd'.1 le_rfl _ _), ea'.2.2.2 rfl, second_at h21]; rfl
  have st : (r₄.run.party (c + 1)).stage = 2 := by rw [j₄.party, (f _).1]
  have live : ¬ (c + 1 = c ∨ (r₄.run.party (c + 1)).done) := by
    rw [PState.done, st, j₄.party, (f _).2.1]; simp [h1]
  have old : Bind.Older c p₂ 0 (c + 1) 0 := ⟨_, m₂ _ List.mem_cons_self, fun n e => by
      obtain rfl := Option.some.inj e
      exact ⟨q₂ _ h21.symm, by show ¬ r₂.note.opened (c + 1) = true; rw [o₂]; exact Bool.false_ne_true⟩,
    _, rfl, by rw [t1]; show (r₂.note.digest (c + 2)).isSome; rw [(j₂.heard le_rfl).2.1]; rfl⟩
  rw [replayer, serve_seq]
  refine Bind.Witness.support_then (a := (z, [r₄], p₂)) (P := fun y : Unit × Runs G κ Γ Yb L × List (List (Bind.Note κ)) =>
    Bind.Replayed c y.2.2 (bases (y.2.1.map Run.note))) ?_ ?_
  · rw [serve_seq, result_seq]
    erw [l₁]
    rw [Option.bind_some, serve_seq, result_seq]
    erw [key]
    rw [Option.bind_some, serve_seq, result_seq]
    erw [l₂]
    rfl
  have hz : (z (c + 1)).2 = some (D, sg (c + 1) (code (c + 1) (D, w.cts (c + 1)))) := by simp only [z, if_pos]
  dsimp only
  rw [sb]
  simp only [giveAt, hz, serve_seq, serve_map, asks, outerCall, serve_call, serve_pure, Option.map_some, Option.getD_some, tracedAt_eq,
    host_deliver c code C nm Mac w.F w.expandA _ pk sg [r₄] r₄ (c + 1) _ _ ik _ _ _ hv (k := 0) rfl live]
  have pass : Ok c code pk r₄ (c + 1) D (some ((D, w'.cts (c + 2)), σ)) :=
    ⟨st, (j₄.heard le_rfl).2.1, rfl, by dsimp only; rw [t1, vσ]; trivial⟩
  have src : origin c code pk [r₄] r₄ (c + 1) D (some ((D, w'.cts (c + 2)), σ)) = some 0 := by
    rw [origin, if_pos pass, Option.bind_some, t1]; exact j₅.source h2 le_rfl
  have ck : Bind.Checks c ([r₄].map Run.base) r₄.base (c + 1) D (some 0) := ⟨(j₄.heard le_rfl).2.1, by rw [t1]; exact (j₅.heard le_rfl).2.1⟩
  refine leaves_bind (P := fun y : _ × Runs G κ Γ Yb L × List (List (Bind.Note κ)) => Bind.Replayed c y.2.2 (bases (y.2.1.map Run.note)))
    (leaves_map _ (leaves_map _ (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => leaves_map _
      (leaves_all (fun g => ⟨0, c + 1, _, 0, rfl, ?_, let ⟨M, a, b⟩ := old; ⟨M, List.mem_cons_of_mem _ a, b⟩⟩) _)))) fun _ h => h
  have st' : (r₄.base.run.party (c + 1)).stage = 2 := st
  simp only [ends, src, nextRun, noteAfter, st', ck]
  simp
end Nunatak.Engine.Keygen.Signed.Witness
