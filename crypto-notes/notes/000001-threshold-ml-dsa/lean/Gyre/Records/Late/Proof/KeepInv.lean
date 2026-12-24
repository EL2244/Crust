import Gyre.Records.Late.Proof.Keep
import Common.Tools.Prog
/-! # Honest code on a fixed table, and the invariant kept -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type}

/-- Reads of a fixed table. -/
def tbl (T : (x : In κ) → x.Out) : (x : Q ⊕ In κ) → Prog Q R (Two R In.Out x)
  | .inl a => call a
  | .inr y => pure (T y)
variable (F : Format κ)
/-- Honest code on a fixed table: data are hashed by the format, and each read but a pad is listed. -/
def det (T : (x : In κ) → x.Out) : (x : Q ⊕ Datum κ ⊕ In κ) → List (Entry κ) →
    Prog Q R (Two R (Two (fun _ => κ.Digest) In.Out) x × List (Entry κ))
  | .inl a, l => (·, l) <$> call (R := R) a
  | .inr (.inl a), l => pure (value (hashes' T) (F.code a), .datum a (value (hashes' T) (F.code a)) :: l)
  | .inr (.inr x), l => pure (T x, if x matches .pad .. then l else .read x (T x) :: l)

theorem via_value (T : (x : In κ) → x.Out) (c : Prog κ.Node (fun _ => κ.Digest) κ.Digest) (h : NoDraw c) :
    (c.via fun x => below (Q := Q) (R := R) (.hash x)).via (tbl T) = pure (value (hashes' T) c) := by
  induction c with
  | ret a => rfl
  | draw _ _ _ => exact h.elim
  | ask x k ih =>
    show ((call (R := Two R In.Out) (.inr (.hash x)) >>= fun v => (k v).via fun x => below (.hash x)).via (tbl T)) = _
    rw [via_bind, via_call]
    exact ih _ (h _)

theorem resolve_det (T : (x : In κ) → x.Out) (hF : ∀ a, NoDraw (F.code a)) (x : Q ⊕ Datum κ ⊕ In κ) (l : List (Entry κ)) :
    (resolve (Q := Q) (R := R) F x l).via (tbl T) = det F T x l := by
  rcases x with a | a | a
  · simp [resolve, det, tbl]
  · simp only [resolve, det, via_map]; rw [via_value T _ (hF a)]; rfl
  · simp [resolve, det, tbl, below]; cases a <;> rfl

theorem serve_det (T : (x : In κ) → x.Out) (hF : ∀ a, NoDraw (F.code a)) (c : Act κ Q R α) (l : List (Entry κ)) :
    (c.serve (resolve F) l).via (tbl T) = c.serve (det F T) l := by
  induction c generalizing l with
  | ret a => rfl
  | draw q k ih =>
    show (Prog.draw q fun b => ((k b).serve (resolve F) l)).via (tbl T) = Prog.draw q fun b => (k b).serve (det F T) l
    simp only [Prog.via]; exact congrArg _ (funext fun b => ih b l)
  | ask x k ih =>
    show ((resolve F x l >>= fun r => (k r.1).serve (resolve F) r.2).via (tbl T)) = (det F T x l >>= fun r => (k r.1).serve (det F T) r.2)
    rw [via_bind, resolve_det F T hF]
    congr 1; funext r; exact ih r.1 r.2

/-! ## What persists -/
theorem Chain.mono {l l' : List (Entry κ)} (h : ∀ e ∈ l, e ∈ l') {head : κ.Digest} {rest : View p} {V : κ.Digest}
    (c : Chain l head rest V) : Chain l' head rest V := by
  induction c with
  | nil => exact .nil
  | snoc _ hm ih => exact .snoc ih (h _ hm)
theorem fits_data {T : (x : In κ) → x.Out} {l : List (Entry κ)} (hF : ∀ e ∈ l, Entry.Fits F T e) {a : Datum κ} {d d' : κ.Digest}
    (h : Entry.datum a d ∈ l) (h' : Entry.datum a d' ∈ l) : d = d' :=
  (hF _ h).trans (hF _ h').symm
theorem fits_reads {T : (x : In κ) → x.Out} {l : List (Entry κ)} (hF : ∀ e ∈ l, Entry.Fits F T e) {x : In κ} {y y' : x.Out}
    (h : Entry.read x y ∈ l) (h' : Entry.read x y' ∈ l) : y = y' :=
  (hF _ h).trans (hF _ h').symm


/-! ## One process per party in a batch -/
variable {ν : Fin p.procs → κ.Digest}
theorem unique_of (hν : Function.Injective ν) {s : State κ} (hB : Bound s.log)
    (hon : ∀ (n : ℕ) x, s.procs[n]? = some x → ∃ h : n < p.procs, x.hello.1 = ν ⟨n, h⟩)
    (hjo : ∀ x ∈ s.procs, ∀ sid M, x.batch = some (sid, M) → ∃ obj key, Entry.datum (.list x.job M obj key) sid ∈ s.log)
    (hli : ∀ x ∈ s.procs, ∀ b ∈ x.batch, b.2 x.party = some x.hello)
    {n m : ℕ} {x y : Proc κ} (hx : s.procs[n]? = some x) (hy : s.procs[m]? = some y) (hp : x.party = y.party) {sid : κ.Digest}
    (hbx : x.batch.map (·.1) = some sid) (hby : y.batch.map (·.1) = some sid) : n = m := by
  obtain ⟨M, ex⟩ := batch_of hbx
  obtain ⟨M', ey⟩ := batch_of hby
  obtain ⟨o, k, l⟩ := hjo x (List.mem_of_getElem? hx) _ _ ex
  obtain ⟨o', k', l'⟩ := hjo y (List.mem_of_getElem? hy) _ _ ey
  have := hB _ _ _ l l'; simp only [Datum.list.injEq] at this; obtain ⟨-, rfl, -, -⟩ := this
  have a := hli x (List.mem_of_getElem? hx) _ ex; have b := hli y (List.mem_of_getElem? hy) _ ey
  simp only at a b; rw [hp] at a; rw [a] at b
  obtain ⟨h₁, e₁⟩ := hon n x hx; obtain ⟨h₂, e₂⟩ := hon m y hy
  have := hν (e₁.symm.trans ((congrArg Prod.fst (Option.some.inj b)).trans e₂))
  simpa using this

theorem member_of_unique {s : State κ} (u : ∀ (n m : ℕ) x y, s.procs[n]? = some x → s.procs[m]? = some y → x.party = y.party →
      ∀ sid, x.batch.map (·.1) = some sid → y.batch.map (·.1) = some sid → n = m)
    {k : ℕ} {y : Proc κ} (hy : s.procs[k]? = some y) {sid : κ.Digest} (hb : y.batch.map (·.1) = some sid) :
    s.member sid y.party = some (y, k) := by
  unfold State.member
  refine find_of_unique (List.mem_zipIdx_iff_getElem?.2 (by simpa using hy)) (by simp [hb]) fun ⟨y', n'⟩ hm hf => ?_
  have hy' : s.procs[n']? = some y' := by simpa using List.mem_zipIdx_iff_getElem?.1 hm
  simp only [decide_eq_true_eq] at hf
  obtain rfl := u n' k y' y hy' hy hf.1 sid hf.2 hb
  rw [hy] at hy'; cases hy'; rfl

/-! ## The fields of the invariant at one process -/
def Joined (s : State κ) (x : Proc κ) : Prop := ∀ sid M, x.batch = some (sid, M) → ∃ obj, Entry.datum (.list x.job M obj x.named) sid ∈ s.log ∧
  ∃ k ∈ x.own, ∃ a γ, Entry.datum (.dealt sid (num x.job.com x.party) k.digests) a ∈ s.log ∧ Entry.read (.challenge a) γ ∈ s.log
def Listed (x : Proc κ) : Prop := ∀ b ∈ x.batch, b.2 x.party = some x.hello
def Tested (s : State κ) (x : Proc κ) : Prop := ∀ b ∈ x.batch, ∀ V ∈ x.seen, Chain s.log V.head V.rest V.V ∧ x.party ∈ V.D ∧ x.job.com.T ≤ #V.D ∧ ∃ h u,
    Entry.datum (.first b.1 x.job.com (count b.2) V.D h u) V.head ∈ s.log ∧ ∀ i, if i ∈ V.D then (b.2 i).isSome ∧ ∃ k ∈ h i,
      if i ∈ p.C then ∃ w key a γ u, (∃ d ∈ κ.pick x.job.com (Late.listed b.2) x.party k.digests, Entry.datum (.parcel w) d ∈ s.log) ∧
        Entry.read (.kappa key b.1 (num x.job.com i) (num x.job.com x.party)) (κ.kappa w) ∈ s.log ∧
        Entry.read (.stream key b.1 (num x.job.com i) (num x.job.com x.party)) u ∈ s.log ∧
        Entry.datum (.dealt b.1 (num x.job.com i) k.digests) a ∈ s.log ∧ Entry.read (.challenge a) γ ∈ s.log ∧
        x.points i = κ.spread (rows x.job b.2) u + κ.item (rows x.job b.2) w ∧
        (∀ e, x.job.com.f < e.val → k.sums e = 0) ∧ ∑ e, x.job.com.point x.party ^ e.val • k.sigma x.job.com b.2 i e = total γ (x.points i)
      else ∃ y ∈ s.member b.1 i, y.1.own = some k else h i = none
def Coined (s : State κ) (x : Proc κ) : Prop :=
  ∀ W ∈ x.seen, ∀ rest r, rest ++ [.coin r] <+: W.rest → ∃ V, Chain s.log W.head rest V ∧ Entry.read (.challenge V) r ∈ s.log
def Said (s : State κ) (x : Proc κ) : Prop := ∀ y rest, (y, rest) ∈ x.said → match y with
    | .vouch V => ∃ W ∈ x.seen, rest <+: W.rest ∧ Chain s.log W.head rest V
    | .shares V d => (∃ W ∈ x.seen, rest <+: W.rest ∧ Chain s.log W.head rest V) ∧ ∃ v, Entry.datum (.body v) d ∈ s.log
    | .vote => True
def Seated (x : Proc κ) : Prop := x.job.com.Ok ∧ 1 ≤ x.job.com.f ∧ x.party ∈ x.job.com.members ∧ ∀ c a, x.job = .reshare c a → (κ.next c).Ok
def Honest (ν : Fin p.procs → κ.Digest) (s : State κ) (n : ℕ) (x : Proc κ) : Prop :=
  x.party ∉ p.C ∧ (∃ h : n < p.procs, x.hello.1 = ν ⟨n, h⟩) ∧
    x.line = (x.job.name.bind (s.stored x.party)).map (·.line) ∧ (x.job.name.isSome → ∃ a ∈ x.line, a.com = x.job.com) ∧
    (x.batch = none → x.own = none ∧ x.seen = none ∧ x.said = [] ∧ x.halted = false)
/-- The fields at one process. -/
structure POK (s : State κ) (x : Proc κ) : Prop where
  (seated : Seated x) (joined : Joined s x) (listed : Listed x) (tested : Tested s x) (coins : Coined s x) (said : Said s x)
theorem Inv.pok {s : State κ} (hI : Inv ν s) {x : Proc κ} (hx : x ∈ s.procs) : POK s x :=
  ⟨hI.sound x hx, hI.joined x hx, hI.listed x hx, hI.tested x hx, hI.coins x hx, hI.said x hx⟩
/-- The fields at one share, one mark and one gift. -/
def ShareOK (s : State κ) (k : Share κ) : Prop := k.party ∉ p.C ∧ k.party ∈ k.line.com.members ∧ match k.line with
    | .born a c sid V rho t => .datum (.name sid V rho t) a ∈ s.log ∧ ∃ x ∈ s.procs, x.party = k.party ∧ x.job = .keygen c ∧
        x.batch.map (·.1) = some sid ∧ ∃ W ∈ x.seen, ∃ rest, rest <+: W.rest ∧ Chain s.log W.head rest V
    | .moved a old c sid V => .datum (.name sid V old.key.1 old.key.2) a ∈ s.log ∧ ∃ x ∈ s.procs, x.job = .reshare c old.name ∧
        x.line = some old ∧ x.batch.map (·.1) = some sid ∧ (s.gift x.party sid V).isSome ∧ (κ.com c).Fit
def MarkOK (s : State κ) (k : Mark κ) : Prop := ∃ x ∈ s.procs, x.job = k.job ∧ x.line = k.line ∧ x.batch.map (·.1) = some k.sid ∧
    ∃ W ∈ x.seen, ∃ rest, rest <+: W.rest ∧ Chain s.log W.head rest k.V
def GiftOK (s : State κ) (y : (Party p × κ.Digest × κ.Digest) × List Fq) : Prop :=
  ∃ x ∈ s.procs, x.party = y.1.1 ∧ (∃ c a, x.job = .reshare c a) ∧ x.batch.map (·.1) = some y.1.2.1 ∧
    ∃ W ∈ x.seen, ∃ rest d, rest ++ [.told] <+: W.rest ∧ Chain s.log W.head rest y.1.2.2 ∧ (.shares y.1.2.2 d, rest) ∈ x.said ∧
      .datum (.body []) d ∈ s.log

def MemberStable (s s' : State κ) : Prop :=
  ∀ sid i z, s.member sid i = some z → ∃ z', s'.member sid i = some z' ∧ z'.1.own = z.1.own ∧ z'.1.job = z.1.job
theorem POK.mono {s s' : State κ} {y : Proc κ} (h : POK s y) (hl : ∀ e ∈ s.log, e ∈ s'.log) (hm : MemberStable s s') : POK s' y := by
  obtain ⟨se, j, l, t, c, sa⟩ := h
  refine ⟨se, fun sid M hb => ?_, l, fun b hb V hV => ?_, fun W hW rest r hr => ?_, fun y' rest hy => ?_⟩
  · obtain ⟨obj, a, k, hk, a', γ, b, c⟩ := j sid M hb
    exact ⟨obj, hl _ a, k, hk, a', γ, hl _ b, hl _ c⟩
  · obtain ⟨c1, c2, c3, h, u, f, g⟩ := t b hb V hV
    refine ⟨c1.mono hl, c2, c3, h, u, hl _ f, fun i => ?_⟩
    have gi := g i
    split at gi
    · rename_i hi
      rw [if_pos hi]
      obtain ⟨m, k, hk, r⟩ := gi
      refine ⟨m, k, hk, ?_⟩
      split at r
      · rename_i hC
        rw [if_pos hC]
        obtain ⟨w, key, a, γ, u', ⟨d, hd, r0⟩, r1, r2, r3, r4, r5, r6⟩ := r
        exact ⟨w, key, a, γ, u', ⟨d, hd, hl _ r0⟩, hl _ r1, hl _ r2, hl _ r3, hl _ r4, r5, r6⟩
      · rename_i hC
        rw [if_neg hC]
        obtain ⟨z, hz, e⟩ := r
        obtain ⟨z', hz', e', -⟩ := hm _ _ z hz
        exact ⟨z', hz', e'.trans e⟩
    · rename_i hi; rw [if_neg hi]; exact gi
  · obtain ⟨V, c1, c2⟩ := c W hW rest r hr
    exact ⟨V, c1.mono hl, hl _ c2⟩
  · have := sa y' rest hy
    cases y' with
    | vouch V => obtain ⟨W, hW, a, b⟩ := this; exact ⟨W, hW, a, b.mono hl⟩
    | shares V d => obtain ⟨⟨W, hW, a, b⟩, v, c⟩ := this; exact ⟨⟨W, hW, a, b.mono hl⟩, v, hl _ c⟩
    | vote => trivial

theorem get_set {l : List (Proc κ)} {n : ℕ} {x x' : Proc κ} (hx : l[n]? = some x) (m : ℕ) :
    (l.set n x')[m]? = if m = n then some x' else l[m]? := by
  split
  · subst_vars; rw [List.getElem?_set_self]; exact (List.getElem?_eq_some_iff.1 hx).1
  · rename_i h; exact List.getElem?_set_ne (Ne.symm h)
theorem mem_set {l : List (Proc κ)} {n : ℕ} {x x' y : Proc κ} (hx : l[n]? = some x) (hy : y ∈ l.set n x') :
    y = x' ∨ ∃ m, m ≠ n ∧ l[m]? = some y := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
  rw [get_set hx] at hm
  split at hm
  · exact .inl (Option.some.inj hm).symm
  · exact .inr ⟨m, by assumption, hm⟩
theorem mem_new {s s' : State κ} {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) (hp : s'.procs = s.procs.set n x') : x' ∈ s'.procs :=
  List.mem_of_getElem? (by rw [hp, get_set hx n, if_pos rfl])
theorem stored_of_append {s s' : State κ} {e : List (Share κ)} (hd : s'.disk = s.disk ++ e) {i : Party p} {a : κ.Digest} {k : Share κ}
    (h : s.stored i a = some k) : s'.stored i a = some k := by
  unfold State.stored at h ⊢; rw [hd, List.find?_append, h]; rfl
theorem gift_of_append {s s' : State κ} {e} (hd : s'.gifts = s.gifts ++ e) {i : Party p} {sid V : κ.Digest}
    (h : (s.gift i sid V).isSome) : (s'.gift i sid V).isSome := by
  unfold State.gift at h ⊢
  rw [Option.isSome_map] at h ⊢
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  rw [hd, List.find?_append, hk]; rfl
theorem named_of_line {x y : Proc κ} (h : y.line = x.line) : y.named = x.named := by simp only [Face.named, h]
theorem Proc.Grows.in_batch {x y : Proc κ} (g : x.Grows y) {sid : κ.Digest} (h : x.batch.map (·.1) = some sid) : y.batch.map (·.1) = some sid := by
  obtain ⟨M, e⟩ := batch_of h; rw [(g.2.2.2.2.1 _ e).1]; rfl
theorem Honest.keep {s s' : State κ} {n : ℕ} {x x' : Proc κ} (h : Honest ν s n x) (g : x.Grows x') {e : List (Share κ)}
    (hd : s'.disk = s.disk ++ e) (hb : x'.batch = none → x' = x) : Honest ν s' n x' := by
  obtain ⟨a, b, c, d, f⟩ := h
  refine ⟨g.1 ▸ a, by rw [g.2.2.2.1]; exact b, ?_, by rw [g.2.1, g.2.2.1]; exact d, fun e => by obtain rfl := hb e; exact f e⟩
  rw [g.2.2.1, g.2.1, g.1]
  cases hn : x.job.name with
  | none => rw [c, hn]; rfl
  | some a =>
    obtain ⟨l, hl, -⟩ := d (by simp [hn])
    rw [hn, Option.mem_def.1 hl] at c
    obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 c.symm
    rw [Option.mem_def.1 hl, Option.bind_some, stored_of_append hd hk, ← e]; rfl

/-- Each process has a later form that keeps its claims. -/
def Carried (s s' : State κ) : Prop := ∀ y ∈ s.procs, ∃ y' ∈ s'.procs, y.Grows y' ∧ ∀ c ∈ y.said, c ∈ y'.said
theorem carried_set {s s' : State κ} {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) (hp : s'.procs = s.procs.set n x')
    (hg : x.Grows x') (hs : ∀ c ∈ x.said, c ∈ x'.said) : Carried s s' := by
  intro y hy
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
  by_cases e : m = n
  · subst e; rw [hx] at hm; cases hm; exact ⟨x', mem_new hx hp, hg, hs⟩
  · exact ⟨y, List.mem_of_getElem? (by rw [hp, get_set hx m, if_neg e]; exact hm), .refl y, fun _ h => h⟩
theorem ShareOK.mono {s s' : State κ} {k : Share κ} (h : ShareOK s k) (hl : ∀ e ∈ s.log, e ∈ s'.log) (grow : Carried s s') {gl}
    (hg : s'.gifts = s.gifts ++ gl) : ShareOK s' k := by
  obtain ⟨party, line, s1⟩ := k
  refine ⟨h.1, h.2.1, ?_⟩
  cases line with
  | born a c sid V rho t =>
    obtain ⟨l, y, hy, a, b, c, W, hW, rest, r1, r2⟩ := h.2.2
    obtain ⟨y', hy', g, -⟩ := grow y hy
    obtain ⟨W', hW', -, w2, w3, -⟩ := g.2.2.2.2.2 W hW
    exact ⟨hl _ l, y', hy', g.1.trans a, g.2.1.trans b, g.in_batch c, W', hW', rest, r1.trans w3, w2 ▸ r2.mono hl⟩
  | moved a old c sid V =>
    obtain ⟨l, y, hy, a, b, c, d, e⟩ := h.2.2
    obtain ⟨y', hy', g, -⟩ := grow y hy
    exact ⟨hl _ l, y', hy', g.2.1.trans a, g.2.2.1.trans b, g.in_batch c, by rw [g.1]; exact gift_of_append hg d, e⟩
theorem MarkOK.mono {s s' : State κ} {k : Mark κ} (h : MarkOK s k) (hl : ∀ e ∈ s.log, e ∈ s'.log) (grow : Carried s s') : MarkOK s' k := by
  obtain ⟨y, hy, a, a', b, W, hW, rest, r1, r2⟩ := h
  obtain ⟨y', hy', g, -⟩ := grow y hy
  obtain ⟨W', hW', -, w2, w3, -⟩ := g.2.2.2.2.2 W hW
  exact ⟨y', hy', g.2.1.trans a, g.2.2.1.trans a', g.in_batch b, W', hW', rest, r1.trans w3, w2 ▸ r2.mono hl⟩
theorem GiftOK.mono {s s' : State κ} {k} (h : GiftOK s k) (hl : ∀ e ∈ s.log, e ∈ s'.log) (grow : Carried s s') : GiftOK s' k := by
  obtain ⟨y, hy, a, a', b, W, hW, rest, d, r1, r2, r3, r4⟩ := h
  obtain ⟨y', hy', g, gs⟩ := grow y hy
  obtain ⟨W', hW', -, w2, w3, -⟩ := g.2.2.2.2.2 W hW
  exact ⟨y', hy', g.1.trans a, by rw [g.2.1]; exact a', g.in_batch b, W', hW', rest, d, r1.trans w3, w2 ▸ r2.mono hl, gs _ r3, hl _ r4⟩

/-- The key of the first data, as `Kept` asks it while the log is bound. -/
def AuxOK (s : State κ) : Prop :=
  ∀ sid c m D h u d, Entry.datum (.first sid c m D h u) d ∈ s.log → ∃ x ∈ s.procs, x.batch.map (·.1) = some sid ∧ u = F.aux x.named
theorem AuxOK.next {s s' : State κ} (hA : AuxOK F s) (grow : Carried s s')
    (new : ∀ sid c m D h u d, Entry.datum (.first sid c m D h u) d ∈ s'.log → Entry.datum (.first sid c m D h u) d ∉ s.log →
      ∃ x ∈ s'.procs, x.batch.map (·.1) = some sid ∧ u = F.aux x.named) : AuxOK F s' := by
  intro sid c m D h u d hm
  by_cases hold : Entry.datum (.first sid c m D h u) d ∈ s.log
  · obtain ⟨y, hy, b, e⟩ := hA sid c m D h u d hold
    obtain ⟨y', hy', g, -⟩ := grow y hy
    exact ⟨y', hy', g.in_batch b, by rw [e, named_of_line g.2.2.1]⟩
  · exact new _ _ _ _ _ _ _ hm hold
/-- What the invariant asks of a list. -/
def ListOK (s : State κ) (job : Job κ) (M : Hellos κ) (obj : Finset (Party p × Party p)) (sid : κ.Digest) : Prop :=
  (∃ x ∈ s.procs, x.job = job ∧ x.batch = some (sid, M) ∧ M x.party = some x.hello) ∧
    job.com.T ≤ count M ∧ count M ≤ job.com.T + job.com.f ∧ (∀ i, (M i).isSome → i ∈ job.com.members) ∧
    (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = job ∧ y.hello = m) ∧
    ∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)

/-- The invariant of a later state, from its processes and from what is new. -/
theorem inv_later {T : (x : In κ) → x.Out} {s s' : State κ} (hI : Inv ν s) (hB : Bound s'.log)
    (hF : ∀ e ∈ s'.log, Entry.Fits F T e) (hl : ∀ e ∈ s.log, e ∈ s'.log) (grow : Carried s s') (stable : MemberStable s s')
    (hon : ∀ (m : ℕ) y, s'.procs[m]? = some y → Honest ν s' m y) (pok : ∀ y ∈ s'.procs, POK s' y)
    {e : List (Share κ)} (hd : s'.disk = s.disk ++ e) {f : List (Mark κ)} (hf : s'.first = f ++ s.first) {gl} (hg : s'.gifts = s.gifts ++ gl)
    {dl : List (ℕ × κ.Digest)} (hdi : s'.disclosed = dl ++ s.disclosed)
    (o_lists : ∀ job M obj key sid, Entry.datum (.list job M obj key) sid ∈ s'.log → Entry.datum (.list job M obj key) sid ∉ s.log →
      ListOK s' job M obj sid)
    (o_firsts : ∀ sid c m D h u dd, Entry.datum (.first sid c m D h u) dd ∈ s'.log → Entry.datum (.first sid c m D h u) dd ∉ s.log →
      ∃ y ∈ s'.procs, y.batch.map (·.1) = some sid ∧ ∃ V ∈ y.seen, V.head = dd ∧ V.D = D)
    (o_aux : AuxOK F s')
    (o_names : ∀ sid V rho t dd, Entry.datum (.name sid V rho t) dd ∈ s'.log → Entry.datum (.name sid V rho t) dd ∉ s.log →
      ∃ k ∈ s'.disk, k.line.name = dd ∧ k.line.sid = sid)
    (o_disk : ∀ k ∈ e, ShareOK s' k) (o_first : ∀ k ∈ f, MarkOK s' k) (o_gift : ∀ y ∈ gl, GiftOK s' y)
    (o_disc : ∀ i sid, (i, sid) ∈ dl → ∃ j, ∃ x ∈ s'.member sid j, i = num x.1.job.com j) : Inv ν s' := by
  constructor
  · exact fun a d d' h h' => fits_data F hF h h'
  · exact fun x y y' h h' => fits_reads F hF h h'
  · exact hon
  · exact fun y hy => (pok y hy).seated
  · exact fun y hy => (pok y hy).joined
  · intro job M obj key sid hL
    by_cases hold : Entry.datum (.list job M obj key) sid ∈ s.log
    · obtain ⟨⟨y, hy, a, b, c⟩, d₁, d₂, d₀, d₃, d₄⟩ := hI.lists job M obj key sid hold
      obtain ⟨y', hy', g, -⟩ := grow y hy
      refine ⟨⟨y', hy', g.2.1.trans a, (g.2.2.2.2.1 _ b).1, by rw [g.1, g.2.2.2.1]; exact c⟩, d₁, d₂, d₀, fun i hi m hm => ?_, d₄⟩
      obtain ⟨z, hz, z1, z2, z3⟩ := d₃ i hi m hm
      obtain ⟨z', hz', g', -⟩ := grow z hz
      exact ⟨z', hz', g'.1.trans z1, g'.2.1.trans z2, g'.2.2.2.1.trans z3⟩
    · exact o_lists job M obj key sid hL hold
  · exact fun y hy => (pok y hy).listed
  · exact fun y hy => (pok y hy).tested
  · intro sid c m D h u dd hD
    by_cases hold : Entry.datum (.first sid c m D h u) dd ∈ s.log
    · obtain ⟨y, hy, b, V, hV, e1, e2⟩ := hI.firsts sid c m D h u dd hold
      obtain ⟨y', hy', g, -⟩ := grow y hy
      obtain ⟨W, hW, w1, w2, -⟩ := g.2.2.2.2.2 V hV
      exact ⟨y', hy', g.in_batch b, W, hW, w2.trans e1, w1.trans e2⟩
    · exact o_firsts sid c m D h u dd hD hold
  · intro sid c c' m m' D D' h h' u u' d d' h₁ h₂
    obtain ⟨y₁, m₁, b₁, e₁⟩ := o_aux _ _ _ _ _ _ _ h₁
    obtain ⟨y₂, m₂, b₂, e₂⟩ := o_aux _ _ _ _ _ _ _ h₂
    obtain ⟨M₁, f₁⟩ := batch_of b₁; obtain ⟨M₂, f₂⟩ := batch_of b₂
    obtain ⟨o₁, l₁, -⟩ := (pok y₁ m₁).joined _ _ f₁
    obtain ⟨o₂, l₂, -⟩ := (pok y₂ m₂).joined _ _ f₂
    have := hB _ _ _ l₁ l₂; simp only [Datum.list.injEq] at this
    rw [e₁, e₂, this.2.2.2]
  · exact fun y hy => (pok y hy).coins
  · exact fun y hy => (pok y hy).said
  · intro k hk
    rw [hd] at hk
    exact (List.mem_append.1 hk).elim (fun hk => ShareOK.mono (hI.disk k hk) hl grow hg) (o_disk k)
  · intro sid V rho t dd hN
    by_cases hold : Entry.datum (.name sid V rho t) dd ∈ s.log
    · obtain ⟨k, hk, a, b⟩ := hI.names sid V rho t dd hold
      exact ⟨k, by rw [hd]; exact List.mem_append_left _ hk, a, b⟩
    · exact o_names sid V rho t dd hN hold
  · intro k hk
    rw [hf] at hk
    exact (List.mem_append.1 hk).elim (o_first k) fun hk => MarkOK.mono (hI.first k hk) hl grow
  · intro k hk
    rw [hg] at hk
    exact (List.mem_append.1 hk).elim (fun hk => GiftOK.mono (hI.gifts k hk) hl grow) (o_gift k)
  · intro i sid hj
    rw [hdi] at hj
    rcases List.mem_append.1 hj with hj | hj
    · exact o_disc i sid hj
    · obtain ⟨j, z, hz, e⟩ := hI.disclosed i sid hj
      obtain ⟨z', hz', -, e'⟩ := stable sid j z hz
      exact ⟨j, z', hz', by rw [e', e]⟩

/-- When one process grows, the first member of each batch stays. -/
theorem stable_set (hν : Function.Injective ν) {s s' : State κ} (hI : Inv ν s) (hB : Bound s'.log) (hl : ∀ e ∈ s.log, e ∈ s'.log)
    {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) (hp : s'.procs = s.procs.set n x') (hg : x.Grows x')
    (hj : ∀ sid M, x'.batch = some (sid, M) → ∃ obj key, Entry.datum (.list x'.job M obj key) sid ∈ s'.log) (hli : Listed x') :
    MemberStable s s' := by
  have gets' (m : ℕ) : s'.procs[m]? = if m = n then some x' else s.procs[m]? := by rw [hp]; exact get_set hx m
  have mems (y : Proc κ) (hy : y ∈ s'.procs) : y = x' ∨ ∃ m, m ≠ n ∧ s.procs[m]? = some y := mem_set hx (hp ▸ hy)
  have uniq : ∀ (m m' : ℕ) y y', s'.procs[m]? = some y → s'.procs[m']? = some y' → y.party = y'.party →
      ∀ sid, y.batch.map (·.1) = some sid → y'.batch.map (·.1) = some sid → m = m' := by
    intro m m' y y' hy hy' hpy sid b b'
    refine unique_of hν hB (fun m y hy => ?_) (fun y hy sid M hb => ?_) (fun y hy => ?_) hy hy' hpy b b'
    · rw [gets' m] at hy; split at hy
      · rename_i hmn; cases hy; obtain ⟨-, q, -⟩ := hI.honest n x hx; rw [hmn, hg.2.2.2.1]; exact q
      · exact (hI.honest m y hy).2.1
    · rcases mems y hy with rfl | ⟨m, -, hm⟩
      · exact hj sid M hb
      · obtain ⟨obj, l, -⟩ := hI.joined y (List.mem_of_getElem? hm) sid M hb; exact ⟨obj, _, hl _ l⟩
    · rcases mems y hy with rfl | ⟨m, -, hm⟩
      · exact hli
      · exact hI.listed y (List.mem_of_getElem? hm)
  intro sid i z hz
  obtain ⟨z1, z2, z3⟩ := member_spec hz
  by_cases hzn : z.2 = n
  · rw [hzn, hx] at z1; cases z1
    obtain ⟨M, eb⟩ := batch_of z3
    refine ⟨(x', n), ?_, (hg.2.2.2.2.1 _ eb).2, hg.2.1⟩
    rw [← z2, ← hg.1]
    exact member_of_unique uniq (by rw [gets' n, if_pos rfl]) (hg.in_batch z3)
  · refine ⟨z, ?_, rfl, rfl⟩
    rw [← z2]; exact member_of_unique uniq (by rw [gets' _, if_neg hzn]; exact z1) z3
/-- When one process grows, all processes keep their fields. -/
theorem procs_set {s s' : State κ} (hI : Inv ν s) (hl : ∀ e ∈ s.log, e ∈ s'.log) (st : MemberStable s s')
    {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x) (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') (hb : x'.batch.isSome)
    {e : List (Share κ)} (hd : s'.disk = s.disk ++ e) (o_pok : POK s' x') :
    (∀ (m : ℕ) y, s'.procs[m]? = some y → Honest ν s' m y) ∧ ∀ y ∈ s'.procs, POK s' y := by
  refine ⟨fun m y hy => ?_, fun y hy => ?_⟩
  · rw [hp, get_set hx] at hy
    split at hy
    · subst_vars; cases hy; exact Honest.keep (hI.honest _ x hx) hg hd fun e => by rw [e] at hb; cases hb
    · exact Honest.keep (hI.honest m y hy) (.refl y) hd fun _ => rfl
  · rcases mem_set hx (hp ▸ hy) with rfl | ⟨m, -, hm⟩
    · exact o_pok
    · exact (hI.pok (List.mem_of_getElem? hm)).mono hl st
/-- Data that the invariant reads in all of the log. -/
def Universal : Entry κ → Prop
  | .datum (.list ..) _ | .datum (.first ..) _ | .datum (.name ..) _ => True
  | _ => False

/-! ## One process changes a little -/
theorem POK.said_cons {s : State κ} {x : Proc κ} (h : POK s x) (c : Claim κ × View p) (hc : match c.1 with
      | .vouch V => ∃ W ∈ x.seen, c.2 <+: W.rest ∧ Chain s.log W.head c.2 V
      | .shares V d => (∃ W ∈ x.seen, c.2 <+: W.rest ∧ Chain s.log W.head c.2 V) ∧ ∃ v, Entry.datum (.body v) d ∈ s.log
      | .vote => True) (b : Bool) : POK s { x with said := c :: x.said, halted := b } := by
  refine ⟨h.seated, h.joined, h.listed, h.tested, h.coins, fun y rest hy => ?_⟩
  rcases List.mem_cons.1 hy with e | hy
  · cases e; exact hc
  · exact h.said y rest hy
theorem POK.halt {s : State κ} {x : Proc κ} (h : POK s x) : POK s { x with halted := true } :=
  ⟨h.seated, h.joined, h.listed, h.tested, h.coins, h.said⟩
theorem POK.next {s : State κ} {x : Proc κ} (h : POK s x) {V : Seen κ} (hV : x.seen = some V) (e : Event p) (d : κ.Digest)
    (hd : Entry.datum (.next V.V e) d ∈ s.log) (hcoin : ∀ r, e = .coin r → Entry.read (.challenge V.V) r ∈ s.log)
    (hch : Chain s.log V.head V.rest V.V) :
    POK s { x with seen := some { V with rest := V.rest ++ [e], V := d } } := by
  obtain ⟨se, j, l, t, c, sa⟩ := h
  refine ⟨se, j, l, fun b hb W hW => ?_, fun W hW rest r hr => ?_, fun y rest hy => ?_⟩
  · cases hW
    obtain ⟨c1, c2, c3, rest'⟩ := t b hb V hV
    exact ⟨.snoc c1 hd, c2, c3, rest'⟩
  · cases hW
    rcases List.prefix_concat_iff.1 hr with e' | e'
    · have := List.append_inj' e' rfl
      obtain ⟨rfl, e''⟩ := this
      simp only [List.cons.injEq, and_true] at e''; subst e''
      exact ⟨V.V, hch, hcoin r rfl⟩
    · exact c V hV rest r e'
  · have := sa y rest hy
    cases y with
    | vouch V' => obtain ⟨W, hW, a, b⟩ := this; rw [hV] at hW; cases hW; exact ⟨_, rfl, a.trans (List.prefix_append _ _), b⟩
    | shares V' d' =>
      obtain ⟨⟨W, hW, a, b⟩, v, c'⟩ := this; rw [hV] at hW; cases hW; exact ⟨⟨_, rfl, a.trans (List.prefix_append _ _), b⟩, v, c'⟩
    | vote => trivial
/-! ## Programs whose calls are of known kinds -/
section Calls
variable {X : Type} {Y : X → Type}
/-- Every call of the program meets `P`. -/
def AllCalls (P : X → Prop) : Prog X Y α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, AllCalls P (k b)
  | .ask x k => P x ∧ ∀ r, AllCalls P (k r)
theorem AllCalls.pure {P : X → Prop} (a : α) : AllCalls (Y := Y) P (pure a) := trivial
theorem AllCalls.bind {β : Type} {P : X → Prop} {c : Prog X Y α} {f : α → Prog X Y β} (hc : AllCalls P c) (hf : ∀ a, AllCalls P (f a)) :
    AllCalls P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => exact ⟨hc.1, fun r => ih r (hc.2 r)⟩
theorem AllCalls.map {β : Type} {P : X → Prop} {c : Prog X Y α} (f : α → β) (hc : AllCalls P c) : AllCalls P (f <$> c) :=
  hc.bind fun _ => trivial
theorem AllCalls.call {P : X → Prop} {x : X} (h : P x) : AllCalls (Y := Y) P (call x) := ⟨h, fun _ => trivial⟩
theorem AllCalls.each {P : X → Prop} {n : ℕ} {f : Fin n → Prog X Y α} (h : ∀ i, AllCalls P (f i)) : AllCalls P (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => rw [Common.each_succ]; exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun _ => trivial
theorem AllCalls.mapM {β : Type} {P : X → Prop} {l : List β} {f : β → Prog X Y α} (h : ∀ b ∈ l, AllCalls P (f b)) :
    AllCalls P (l.mapM f) := by
  induction l with
  | nil => exact trivial
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (List.mem_cons_self)).bind fun a => (ih fun b hb => h b (List.mem_cons_of_mem _ hb)).bind fun _ => trivial
theorem AllCalls.foldlM {β : Type} {P : X → Prop} {l : List β} {f : α → β → Prog X Y α} (h : ∀ a, ∀ b ∈ l, AllCalls P (f a b)) (a : α) :
    AllCalls P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact trivial
  | cons b l ih =>
    rw [List.foldlM_cons]
    exact (h a b (List.mem_cons_self)).bind fun a' => ih (fun a b hb => h a b (List.mem_cons_of_mem _ hb)) a'
theorem AllCalls.serve_inv {Q' σ' : Type} {R' : Q' → Type} {P : X → Prop} {I : σ' → Prop} (h : (x : X) → σ' → Prog Q' R' (Y x × σ'))
    (hh : ∀ x s, P x → I s → Leaves (fun y => I y.2) (h x s)) {c : Prog X Y α} (hc : AllCalls P c) {s : σ'} (hs : I s) :
    Leaves (fun y => I y.2) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b (hc b) hs
  | ask x k ih => exact lv_bind' (hh x s hc.1 hs) fun r hr => ih r.1 (hc.2 r.1) hr
end Calls
end Gyre.Records.Late
