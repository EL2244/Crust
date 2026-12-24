import Gyre.Late.Proof.Keep
import Common.Tools.Prog
/-! # Honest code on a fixed table, and the invariant kept -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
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
theorem stored_append (s : State κ) (extra : List (Share κ)) {i : Party p} {a : κ.Digest} {k : Share κ} (h : s.stored i a = some k) :
    ({ s with disk := s.disk ++ extra } : State κ).stored i a = some k := by
  unfold State.stored at h ⊢; simp only [List.find?_append, h, Option.some_or]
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
def Joined (s : State κ) (x : Proc κ) : Prop := ∀ sid M, x.batch = some (sid, M) → ∃ obj, Entry.datum (.list x.job M obj (s.named x)) sid ∈ s.log ∧
  ∃ k ∈ x.own, ∃ a γ, Entry.datum (.dealt sid x.party k.digests) a ∈ s.log ∧ Entry.read (.challenge a) γ ∈ s.log
def Listed (x : Proc κ) : Prop := ∀ b ∈ x.batch, b.2 x.party = some x.hello
def Tested (s : State κ) (x : Proc κ) : Prop := ∀ b ∈ x.batch, ∀ V ∈ x.seen, Chain s.log V.head V.rest V.V ∧ x.party ∈ V.D ∧ p.T ≤ #V.D ∧ ∃ h u,
    Entry.datum (.first b.1 V.D h u) V.head ∈ s.log ∧ ∀ i, if i ∈ V.D then (b.2 i).isSome ∧ ∃ k ∈ h i,
      if i ∈ p.C then ∃ w key a γ u, (∃ d ∈ κ.pick (Late.listed b.2) x.party k.digests, Entry.datum (.parcel w) d ∈ s.log) ∧
        Entry.read (.kappa key b.1 i x.party) (κ.kappa w) ∈ s.log ∧ Entry.read (.stream key b.1 i x.party) u ∈ s.log ∧
        Entry.datum (.dealt b.1 i k.digests) a ∈ s.log ∧ Entry.read (.challenge a) γ ∈ s.log ∧
        x.points i = κ.spread (rows x.job b.2) u + κ.item (rows x.job b.2) w ∧
        ∑ e, point x.party ^ e.val • k.sigma b.2 i e = total γ (x.points i)
      else ∃ y ∈ s.member b.1 i, y.1.own = some k else h i = none
def Coined (s : State κ) (x : Proc κ) : Prop :=
  ∀ W ∈ x.seen, ∀ rest r, rest ++ [.coin r] <+: W.rest → ∃ V, Chain s.log W.head rest V ∧ Entry.read (.challenge V) r ∈ s.log
def Said (s : State κ) (x : Proc κ) : Prop := ∀ y rest, (y, rest) ∈ x.said → match y with
    | .vouch V => ∃ W ∈ x.seen, rest <+: W.rest ∧ Chain s.log W.head rest V
    | .shares V d => (∃ W ∈ x.seen, rest <+: W.rest ∧ Chain s.log W.head rest V) ∧ ∃ v, Entry.datum (.body v) d ∈ s.log
    | .vote => True
def Honest (ν : Fin p.procs → κ.Digest) (s : State κ) (n : ℕ) (x : Proc κ) : Prop :=
  x.party ∉ p.C ∧ (∃ h : n < p.procs, x.hello.1 = ν ⟨n, h⟩) ∧ (∀ c a w B, x.job = .sign c a w B → (s.stored x.party a).isSome) ∧
    (x.batch = none → x.own = none ∧ x.seen = none ∧ x.said = [] ∧ x.halted = false)
/-- The fields at one process. -/
structure POK (s : State κ) (x : Proc κ) : Prop where
  (joined : Joined s x) (listed : Listed x) (tested : Tested s x) (coins : Coined s x) (said : Said s x)
theorem Inv.pok {s : State κ} (hI : Inv ν s) {x : Proc κ} (hx : x ∈ s.procs) : POK s x :=
  ⟨hI.joined x hx, hI.listed x hx, hI.tested x hx, hI.coins x hx, hI.said x hx⟩

def MemberStable (s s' : State κ) : Prop :=
  ∀ sid i z, s.member sid i = some z → ∃ z', s'.member sid i = some z' ∧ z'.1.own = z.1.own
theorem POK.mono {s s' : State κ} {y : Proc κ} (h : POK s y) (hl : ∀ e ∈ s.log, e ∈ s'.log) (hn : s'.named y = s.named y)
    (hm : MemberStable s s') : POK s' y := by
  obtain ⟨j, l, t, c, sa⟩ := h
  refine ⟨fun sid M hb => ?_, l, fun b hb V hV => ?_, fun W hW rest r hr => ?_, fun y' rest hy => ?_⟩
  · obtain ⟨obj, a, k, hk, a', γ, b, c⟩ := j sid M hb
    exact ⟨obj, hn ▸ hl _ a, k, hk, a', γ, hl _ b, hl _ c⟩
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
        obtain ⟨z', hz', e'⟩ := hm _ _ z hz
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
theorem stored_of_append {s s' : State κ} {e : List (Share κ)} (hd : s'.disk = s.disk ++ e) {i : Party p} {a : κ.Digest} {k : Share κ}
    (h : s.stored i a = some k) : s'.stored i a = some k := by
  unfold State.stored at h ⊢; rw [hd, List.find?_append, h]; rfl
theorem named_of_append {s s' : State κ} {e : List (Share κ)} (hd : s'.disk = s.disk ++ e) {x : Proc κ}
    (h : ∀ c a w B, x.job = .sign c a w B → (s.stored x.party a).isSome) : s'.named x = s.named x := by
  unfold State.named State.key
  cases hj : x.job with
  | keygen c => rfl
  | sign c a w B =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h c a w B hj)
    simp only [stored_of_append hd hk, hk]

theorem inv_set (hν : Function.Injective ν) {T : (x : In κ) → x.Out} {s s' : State κ} (hI : Inv ν s) (hB : Bound s'.log)
    (hF : ∀ e ∈ s'.log, Entry.Fits F T e) (hl : s.log <:+ s'.log) {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x)
    (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') {e : List (Share κ)} (hd : s'.disk = s.disk ++ e)
    {f : List (Job κ × κ.Digest × κ.Digest × ℕ)} (hf : s'.first = f ++ s.first) {dl : List (Party p × κ.Digest)}
    (hdi : s'.disclosed = dl ++ s.disclosed) (o_hon : Honest ν s' n x') (o_pok : POK s' x')
    (o_lists : ∀ job M obj key sid, Entry.datum (.list job M obj key) sid ∈ s'.log → Entry.datum (.list job M obj key) sid ∉ s.log →
      (∃ y ∈ s'.procs, y.job = job ∧ y.batch = some (sid, M) ∧ M y.party = some y.hello) ∧
      p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s'.procs, y.party = i ∧ y.job = job ∧ y.hello = m) ∧
      ∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C))
    (o_firsts : ∀ sid D h u dd, Entry.datum (.first sid D h u) dd ∈ s'.log → Entry.datum (.first sid D h u) dd ∉ s.log →
      ∃ y ∈ s'.procs, y.batch.map (·.1) = some sid ∧ ∃ V ∈ y.seen, V.head = dd ∧ V.D = D)
    (o_aux : ∀ sid D h u d, Entry.datum (.first sid D h u) d ∈ s'.log → ∃ y ∈ s'.procs, y.batch.map (·.1) = some sid ∧ u = F.aux (s'.named y))
    (o_names : ∀ sid V rho t dd, Entry.datum (.name sid V rho t) dd ∈ s'.log → Entry.datum (.name sid V rho t) dd ∉ s.log →
      ∃ k ∈ s'.disk, k.name = dd ∧ k.sid = sid)
    (o_disk : ∀ k ∈ e, ∃ y ∈ s'.procs, y.party = k.party ∧ (∃ c, y.job = .keygen c) ∧ y.batch.map (·.1) = some k.sid ∧
      ∃ W ∈ y.seen, ∃ rest V, rest <+: W.rest ∧ Chain s'.log W.head rest V ∧ Entry.datum (.name k.sid V k.rho k.t) k.name ∈ s'.log)
    (o_first : ∀ job sid V k, (job, sid, V, k) ∈ f → ∃ y ∈ s'.procs, y.job = job ∧ y.batch.map (·.1) = some sid ∧
      ∃ W ∈ y.seen, ∃ rest, rest <+: W.rest ∧ Chain s'.log W.head rest V)
    (o_disc : ∀ j sid, (j, sid) ∈ dl → (s'.member sid j).isSome) : Inv ν s' := by
  have hl' : ∀ e ∈ s.log, e ∈ s'.log := fun _ h => hl.subset h
  have gets := get_set (x' := x') hx
  have gets' (m : ℕ) : s'.procs[m]? = if m = n then some x' else s.procs[m]? := by rw [hp]; exact gets m
  have mems (y : Proc κ) (hy : y ∈ s'.procs) : y = x' ∨ ∃ m, m ≠ n ∧ s.procs[m]? = some y := mem_set hx (hp ▸ hy)
  have mem_old (m : ℕ) (y : Proc κ) (hm : m ≠ n) (hy : s.procs[m]? = some y) : y ∈ s'.procs :=
    List.mem_of_getElem? (by rw [gets' m, if_neg hm]; exact hy)
  have mem_new : x' ∈ s'.procs := List.mem_of_getElem? (by rw [gets' n, if_pos rfl])
  have hon (m : ℕ) (y : Proc κ) (hy : s'.procs[m]? = some y) : Honest ν s' m y := by
    rw [gets' m] at hy
    split at hy
    · subst_vars; cases hy; exact o_hon
    · obtain ⟨a, b, c, d⟩ := hI.honest m y hy
      exact ⟨a, b, fun c' a' w B h => by
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (c c' a' w B h); rw [stored_of_append hd hk]; rfl, d⟩
  have named_old (m : ℕ) (y : Proc κ) (hy : s.procs[m]? = some y) : s'.named y = s.named y :=
    named_of_append hd (hI.honest m y hy).2.2.1
  have pok_x : POK s x := hI.pok (List.mem_of_getElem? hx)
  have uniq : ∀ (m m' : ℕ) y y', s'.procs[m]? = some y → s'.procs[m']? = some y' → y.party = y'.party →
      ∀ sid, y.batch.map (·.1) = some sid → y'.batch.map (·.1) = some sid → m = m' := by
    intro m m' y y' hy hy' hpy sid hb hb'
    refine unique_of hν hB (fun m y hy => (hon m y hy).2.1) (fun y hy sid M hb => ?_) (fun y hy => ?_) hy hy' hpy hb hb'
    · rcases mems y hy with rfl | ⟨m, -, hm⟩
      · obtain ⟨obj, l, -⟩ := o_pok.joined sid M hb; exact ⟨obj, _, l⟩
      · obtain ⟨obj, l, -⟩ := hI.joined y (List.mem_of_getElem? hm) sid M hb; exact ⟨obj, _, hl' _ l⟩
    · rcases mems y hy with rfl | ⟨m, -, hm⟩
      · exact o_pok.listed
      · exact hI.listed y (List.mem_of_getElem? hm)
  have stable : MemberStable s s' := by
    intro sid i z hz
    obtain ⟨h1, h2, h3⟩ := member_spec hz
    by_cases hzn : z.2 = n
    · rw [hzn, hx] at h1; cases h1
      obtain ⟨M, eb⟩ := batch_of h3
      have hb' : x'.batch = some (sid, M) := (hg.2.2.2.1 _ eb).1
      refine ⟨(x', n), ?_, (hg.2.2.2.1 _ eb).2⟩
      rw [← h2, ← hg.1]
      exact member_of_unique uniq (by rw [gets' n, if_pos rfl]) (by simp [hb'])
    · refine ⟨z, ?_, rfl⟩
      have e' : s'.procs[z.2]? = some z.1 := by rw [gets' _, if_neg hzn]; exact h1
      rw [← h2]; exact member_of_unique uniq e' h3
  have pok_old (m : ℕ) (y : Proc κ) (hm : m ≠ n) (hy : s.procs[m]? = some y) : POK s' y :=
    (hI.pok (List.mem_of_getElem? hy)).mono hl' (named_old m y hy) stable
  have pok (y : Proc κ) (hy : y ∈ s'.procs) : POK s' y := by
    rcases mems y hy with rfl | ⟨m, hm, hy'⟩
    · exact o_pok
    · exact pok_old m y hm hy'
  -- a process of s grows into one of s'
  have grow (y : Proc κ) (hy : y ∈ s.procs) : ∃ y' ∈ s'.procs, y.Grows y' := by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    by_cases e : m = n
    · subst e; rw [hx] at hm; cases hm; exact ⟨x', mem_new, hg⟩
    · exact ⟨y, mem_old m y e hm, .refl y⟩
  constructor
  · exact fun a d d' h h' => fits_data F hF h h'
  · exact fun x y y' h h' => fits_reads F hF h h'
  · exact hon
  · exact fun y hy => (pok y hy).joined
  · intro job M obj key sid hL
    by_cases hold : Entry.datum (.list job M obj key) sid ∈ s.log
    · obtain ⟨⟨y, hy, a, b, c⟩, d₁, d₂, d₃, d₄⟩ := hI.lists job M obj key sid hold
      obtain ⟨y', hy', g⟩ := grow y hy
      refine ⟨⟨y', hy', g.2.1.trans a, (g.2.2.2.1 _ b).1, by rw [g.1, g.2.2.1]; exact c⟩, d₁, d₂, fun i hi m hm => ?_, d₄⟩
      obtain ⟨z, hz, z1, z2, z3⟩ := d₃ i hi m hm
      obtain ⟨z', hz', g'⟩ := grow z hz
      exact ⟨z', hz', g'.1.trans z1, g'.2.1.trans z2, g'.2.2.1.trans z3⟩
    · exact o_lists job M obj key sid hL hold
  · exact fun y hy => (pok y hy).listed
  · exact fun y hy => (pok y hy).tested
  · intro sid D h u dd hD
    by_cases hold : Entry.datum (.first sid D h u) dd ∈ s.log
    · obtain ⟨y, hy, b, V, hV, e1, e2⟩ := hI.firsts sid D h u dd hold
      obtain ⟨y', hy', g⟩ := grow y hy
      obtain ⟨M, eb⟩ := batch_of b
      obtain ⟨W, hW, w1, w2, -⟩ := g.2.2.2.2 V hV
      exact ⟨y', hy', by rw [(g.2.2.2.1 _ eb).1]; rfl, W, hW, w2.trans e1, w1.trans e2⟩
    · exact o_firsts sid D h u dd hD hold
  · intro sid D D' h h' u u' d d' h₁ h₂
    obtain ⟨y₁, m₁, b₁, e₁⟩ := o_aux _ _ _ _ _ h₁
    obtain ⟨y₂, m₂, b₂, e₂⟩ := o_aux _ _ _ _ _ h₂
    obtain ⟨M₁, f₁⟩ := batch_of b₁; obtain ⟨M₂, f₂⟩ := batch_of b₂
    obtain ⟨o₁, l₁, -⟩ := (pok y₁ m₁).joined _ _ f₁
    obtain ⟨o₂, l₂, -⟩ := (pok y₂ m₂).joined _ _ f₂
    have := hB _ _ _ l₁ l₂; simp only [Datum.list.injEq] at this
    rw [e₁, e₂, this.2.2.2]
  · exact fun y hy => (pok y hy).coins
  · exact fun y hy => (pok y hy).said
  · intro k hk
    rw [hd] at hk
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨y, hy, a, b, c, W, hW, rest, V, r1, r2, r3⟩ := hI.disk k hk
      obtain ⟨y', hy', g⟩ := grow y hy
      obtain ⟨M, eb⟩ := batch_of c
      obtain ⟨W', hW', -, w2, w3, -⟩ := g.2.2.2.2 W hW
      exact ⟨y', hy', g.1.trans a, by rw [g.2.1]; exact b, by rw [(g.2.2.2.1 _ eb).1]; rfl, W', hW', rest, V, r1.trans w3,
        w2 ▸ r2.mono hl', hl' _ r3⟩
    · exact o_disk k hk
  · intro sid V rho t dd hN
    by_cases hold : Entry.datum (.name sid V rho t) dd ∈ s.log
    · obtain ⟨k, hk, a, b⟩ := hI.names sid V rho t dd hold
      exact ⟨k, by rw [hd]; exact List.mem_append_left _ hk, a, b⟩
    · exact o_names sid V rho t dd hN hold
  · intro job sid V k hk
    rw [hf] at hk
    rcases List.mem_append.1 hk with hk | hk
    · exact o_first job sid V k hk
    · obtain ⟨y, hy, a, b, W, hW, rest, r1, r2⟩ := hI.first job sid V k hk
      obtain ⟨y', hy', g⟩ := grow y hy
      obtain ⟨M, eb⟩ := batch_of b
      obtain ⟨W', hW', -, w2, w3, -⟩ := g.2.2.2.2 W hW
      exact ⟨y', hy', g.2.1.trans a, by rw [(g.2.2.2.1 _ eb).1]; rfl, W', hW', rest, r1.trans w3, w2 ▸ r2.mono hl'⟩
  · intro j sid hj
    rw [hdi] at hj
    rcases List.mem_append.1 hj with hj | hj
    · exact o_disc j sid hj
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hI.disclosed j sid hj)
      obtain ⟨z', hz', -⟩ := stable sid j z hz
      rw [hz']; rfl

/-- The key of the first data, as Kept asks it while the log is bound. -/
def AuxOK (s : State κ) : Prop :=
  ∀ sid D h u d, Entry.datum (.first sid D h u) d ∈ s.log → ∃ x ∈ s.procs, x.batch.map (·.1) = some sid ∧ u = F.aux (s.named x)
/-- Data that the invariant reads in all of the log. -/
def Universal : Entry κ → Prop
  | .datum (.list ..) _ | .datum (.first ..) _ | .datum (.name ..) _ => True
  | _ => False
theorem named_disk {s s' : State κ} (hd : s'.disk = s.disk) (x : Proc κ) : s'.named x = s.named x := by
  simp only [State.named, State.key, State.stored, hd]

/-- A step that changes one process a little and hashes no list, first transcript or name. -/
theorem inv_simple (hν : Function.Injective ν) {T : (x : In κ) → x.Out} {s s' : State κ} (hI : Inv ν s) (hA : AuxOK F s)
    (hB : Bound s'.log) (hF : ∀ e ∈ s'.log, Entry.Fits F T e) (hl : s.log <:+ s'.log)
    (hnew : ∀ e ∈ s'.log, e ∉ s.log → ¬ Universal e) {n : ℕ} {x x' : Proc κ} (hx : s.procs[n]? = some x)
    (hp : s'.procs = s.procs.set n x') (hg : x.Grows x') (hd : s'.disk = s.disk) (hf : s'.first = s.first)
    (hdi : s'.disclosed = s.disclosed) (o_hon : Honest ν s' n x') (o_pok : POK s' x') : Inv ν s' ∧ AuxOK F s' := by
  have mem_new : x' ∈ s'.procs := List.mem_of_getElem? (by rw [hp, get_set hx n, if_pos rfl])
  have grow (y : Proc κ) (hy : y ∈ s.procs) : ∃ y' ∈ s'.procs, y.Grows y' ∧ y'.job = y.job ∧ y'.party = y.party := by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    by_cases e : m = n
    · subst e; rw [hx] at hm; cases hm; exact ⟨x', mem_new, hg, hg.2.1, hg.1⟩
    · exact ⟨y, List.mem_of_getElem? (by rw [hp, get_set hx m, if_neg e]; exact hm), .refl y, rfl, rfl⟩
  have aux' : AuxOK F s' := by
    intro sid D h u dd hm
    by_cases hold : Entry.datum (.first sid D h u) dd ∈ s.log
    · obtain ⟨y, hy, b, e⟩ := hA sid D h u dd hold
      obtain ⟨y', hy', g, gj, gp⟩ := grow y hy
      obtain ⟨M, eb⟩ := batch_of b
      refine ⟨y', hy', by rw [(g.2.2.2.1 _ eb).1]; rfl, ?_⟩
      rw [e, named_disk hd]; simp only [State.named, State.key, gj, gp]
    · exact absurd trivial (hnew _ hm hold)
  refine ⟨inv_set F hν hI hB hF hl hx hp hg (e := []) (by simp [hd]) (f := []) (by simp [hf]) (dl := []) (by simp [hdi]) o_hon o_pok
    (fun _ _ _ _ _ hm hold => absurd trivial (hnew _ hm hold)) (fun _ _ _ _ _ hm hold => absurd trivial (hnew _ hm hold)) aux'
    (fun _ _ _ _ _ hm hold => absurd trivial (hnew _ hm hold)) (by simp) (by simp) (by simp), aux'⟩

/-! ## One process changes a little -/
theorem POK.said_cons {s : State κ} {x : Proc κ} (h : POK s x) (c : Claim κ × View p) (hc : match c.1 with
      | .vouch V => ∃ W ∈ x.seen, c.2 <+: W.rest ∧ Chain s.log W.head c.2 V
      | .shares V d => (∃ W ∈ x.seen, c.2 <+: W.rest ∧ Chain s.log W.head c.2 V) ∧ ∃ v, Entry.datum (.body v) d ∈ s.log
      | .vote => True) (b : Bool) : POK s { x with said := c :: x.said, halted := b } := by
  refine ⟨h.joined, h.listed, h.tested, h.coins, fun y rest hy => ?_⟩
  rcases List.mem_cons.1 hy with e | hy
  · cases e; exact hc
  · exact h.said y rest hy
theorem POK.halt {s : State κ} {x : Proc κ} (h : POK s x) : POK s { x with halted := true } :=
  ⟨h.joined, h.listed, h.tested, h.coins, h.said⟩
theorem POK.next {s : State κ} {x : Proc κ} (h : POK s x) {V : Seen κ} (hV : x.seen = some V) (e : Event p) (d : κ.Digest)
    (hd : Entry.datum (.next V.V e) d ∈ s.log) (hcoin : ∀ r, e = .coin r → Entry.read (.challenge V.V) r ∈ s.log)
    (hch : Chain s.log V.head V.rest V.V) :
    POK s { x with seen := some { V with rest := V.rest ++ [e], V := d } } := by
  obtain ⟨j, l, t, c, sa⟩ := h
  refine ⟨j, l, fun b hb W hW => ?_, fun W hW rest r hr => ?_, fun y rest hy => ?_⟩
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
end Gyre.Late
