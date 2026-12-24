import Gyre.Party.Many.Proof.Eval
import Gyre.Party.Bridge.Proof.OuterJoin
/-! # Tools for the moves of callers: notes, names of records and tasks, and lookups on the disks -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Node Code Calm Record Held calm_hash calm_signedBy)
export Gyre.Party.Bridge (bytes_back digest_back fixed_map_sample set_map set_findSome couple_at record_congr task_congr)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β γ : Type} {H : Bytes → Out} {E : Rho → Mat} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}
  {z : Ring p (primitives p κ K)} {h : (x : Service p.N (primitives p κ K)) → TBook p κ K → PMF (x.Reply × TBook p κ K)} {d : Desk p} {s : TState p κ K}
  {b : TBook p κ K} {c : Committee}

theorem rc_calm {o} {c : Code p (primitives p κ K) α} (hc : Calm o c) : rc gt (tabSvc z) c b = .pure (evC gt z b c, b) := by
  induction c with
  | ret a => rfl
  | draw => exact False.elim hc
  | ask x k ih =>
    rcases x with x | x
    · have : tabSvc z x b = .pure (look z b x, b) := by
        rw [← det_reads (R := default) hc.1]; cases x <;> first | rfl | exact False.elim hc.1
      simp only [rc, lawWith, fixedN, Records.Typed.fixedly, this, PMF.pure_bind]; exact ih _ (hc.2 _)
    · have : fixedN gt (tabSvc z) (.inr x) b = .pure (gt x, b) := by
        cases x <;> first | rfl | exact absurd rfl (hc.1 _ _ _ _)
      simp only [rc, lawWith, this, PMF.pure_bind]; exact ih _ (hc.2 _)
theorem rc_step {o} {c : Code p (primitives p κ K) α} (hc : Calm o c) (f : α → Code p (primitives p κ K) β) :
    rc gt (tabSvc z) (c >>= f) b = rc gt (tabSvc z) (f (evC gt z b c)) b := by rw [rc_bind, rc_calm hc, PMF.pure_bind]
/-- One signature: the coins at one digest on the left, a draw of the service on the right. -/
theorem couple_sign {j} (hj : j ∉ p.C) (m : Bytes) (i : Seed) {Rel : α → β → Prop} {f : (Seed → Seed32) → α} {k : _ → PMF β}
    (h : ∀ R, ∃ y, k (some (κ.sign (z.id j).2 m (List.ofFn (R i))), { b with signed := (j, m) :: b.signed }) = .pure y ∧ Rel (f R) y) :
    Coupled Rel 1 0 ((unif (Seed → Seed32)).map f) ((tabSvc z (.sign j m) b).bind k) := by
  rw [real_sign hj]; exact Eq.mp (congrArg (Coupled Rel 1 0 _) (PMF.bind_map _ _ k).symm) (couple_at i h)
theorem couple_signed {j} (hj : j ∉ p.C) (m : Bytes) (i : Seed) {Rel : α → β → Prop} {f : (Seed → Seed32) → α} {g : _ → γ} {k : γ → PMF β}
    (h : ∀ R, ∃ y, k (g (some (κ.sign (z.id j).2 m (List.ofFn (R i))), { b with signed := (j, m) :: b.signed })) = .pure y ∧ Rel (f R) y) :
    Coupled Rel 1 0 ((unif (Seed → Seed32)).map f) (((tabSvc z (.sign j m) b).map g).bind k) :=
  Eq.mp (congrArg (Coupled Rel 1 0 _) (PMF.bind_map _ g k).symm) (couple_sign hj m i h)
omit [Width] in
theorem sign_seen (g : Table) (sk : Bytes) (u) (e : Digest) (r) :
    (Party.oracles κ g).sign sk (text (useText u)) (digestBytes e) r = κ.sign sk (enc (u, e)) r := if_pos (by cases u <;> simp [useText, text])
theorem Rooted.sk {v : Locks p K} (r : Rooted gt gp v z) (j : Party p) (f) :
    (identity κ v.ids j f).sk = (z.id j).2 ∧ (identity κ v.ids j f).vk = z.public j :=
  ⟨(congrArg Prod.snd (r.id j)).symm, (congrArg Prod.fst (r.id j)).symm⟩

/-! ## Code that only adds notes -/
variable (gt gp) in
/-- The code has the value `a` and adds notes alone, and each list that holds the kept texts meets `P`. -/
def Notes (c : Tr p κ K α) (a : α) (P : List (Bytes × Bytes) → Prop) : Prop := ∀ d, ∃ d', Grown d d' ∧ (∀ l, (∀ e ∈ d'.kept, e ∈ l) → P l) ∧
  ∀ H E z h s b, rt H E gt gp z h c d s b = .pure (((a, d'), s), b)
namespace Notes
variable {c : Tr p κ K α} {a : α} {P Q : List (Bytes × Bytes) → Prop}
theorem val (v : ∀ d, Val gt gp d c a) : Notes gt gp c a fun _ => True := fun d => ⟨d, .refl d, fun _ _ => trivial, v d⟩
theorem pure (a : α) : Notes gt gp (pure a) a fun _ => True := val fun _ => .pure a
theorem mono (v : Notes gt gp c a P) (k : ∀ l, P l → Q l) : Notes gt gp c a Q := fun d =>
  let ⟨d', g, q, e⟩ := v d; ⟨d', g, fun l hl => k l (q l hl), e⟩
theorem bind {f : α → Tr p κ K β} {e} (v : Notes gt gp c a P) (w : Notes gt gp (f a) e Q) : Notes gt gp (c >>= f) e fun l => P l ∧ Q l := fun d => by
  obtain ⟨d₁, g₁, q₁, e₁⟩ := v d
  obtain ⟨d₂, g₂, q₂, e₂⟩ := w d₁
  exact ⟨d₂, g₁.trans g₂, fun l hl => ⟨q₁ l fun e he => hl e (g₂.kept e he), q₂ l hl⟩, fun _ _ _ _ _ _ => by rw [rt_bind, e₁, PMF.pure_bind]; exact e₂ ..⟩
theorem map (f : α → β) (v : Notes gt gp c a P) : Notes gt gp (f <$> c) (f a) P := by
  rw [map_eq_pure_bind]; exact mono (bind v (pure _)) fun _ => And.left
theorem mapM {f : β → Tr p κ K α} {φ : β → α} {R : β → List (Bytes × Bytes) → Prop} (l : List β) (v : ∀ e, Notes gt gp (f e) (φ e) (R e)) :
    Notes gt gp (l.mapM f) (l.map φ) fun k => ∀ e ∈ l, R e k := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact (pure _).mono fun _ _ => nofun
  | cons e l ih => simp only [List.mapM_cons]; exact mono (bind (v e) (bind ih (pure _))) fun _ q => List.forall_mem_cons.2 ⟨q.1, q.2.1⟩
theorem elim {o : Option β} {f : β → Tr p κ K α} {φ : β → α} {R : β → List (Bytes × Bytes) → Prop} (v : ∀ e, Notes gt gp (f e) (φ e) (R e)) :
    Notes gt gp (o.elim (Pure.pure a) f) (o.elim a φ) fun k => ∀ e ∈ o, R e k := by
  cases o
  exacts [(pure _).mono fun _ _ => nofun, (v _).mono fun _ q _ e => Option.some.inj e ▸ q]
/-- A coupling may go on from the desk after the notes. -/
theorem next {L : PMF γ} {Rel : γ → _ → Prop} {f : α → Tr p κ K β} (v : Notes gt gp c a P)
    (k : ∀ d', Grown d d' → (∀ l, (∀ e ∈ d'.kept, e ∈ l) → P l) → Coupled Rel 1 0 L (rt H E gt gp z h (f a) d' s b)) :
    Coupled Rel 1 0 L (rt H E gt gp z h (c >>= f) d s b) := by
  obtain ⟨d', g, q, e⟩ := v d
  rw [rt_bind, e, PMF.pure_bind]; exact k d' g q
end Notes
theorem length_digest (k u) : ((seen κ gt gp).digest k u).length = 64 := List.length_ofFn
theorem notes_kept (k u) : Notes gt gp (noteKept κ K wd k u) ((seen κ gt gp).digest k u) fun l => u.length + 1 < 2 ^ 64 → Kept gt gp l k u := fun d =>
  ⟨_, grown_filed d (byte k :: u) _, fun _ hl hu => hl _ (mem_filed d _ hu), fun _ _ _ _ _ _ => by
    rw [← bind_pure (noteKept κ K wd k u), rt_kept]; rfl⟩
theorem notes_sig (k u) : Notes gt gp (noteSig κ K wd k u) ((seen κ gt gp).digest k u) fun _ => True := fun d =>
  ⟨_, grown_noted d (byte k :: u) _, fun _ _ => trivial, fun _ _ _ _ _ _ => by rw [← bind_pure (noteSig κ K wd k u), rt_note]; rfl⟩
omit [Width] in
theorem purpose_short (F : Formed p c) : (purposeText c).length + 1 < 2 ^ 64 := by
  obtain ⟨a₁, a₂, a₃, -, -, a₆, a₇, -⟩ := F
  simp only [purposeText, List.length_append, a₁, a₂, a₃, length_rows a₇, List.length_cons, List.length_nil]; omega
omit [Width] in
theorem links_short (F : c.keys.length ≤ 128) : (c.all.flatMap c.linkKey).length ≤ 128 * kemBytes := by
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ kemBytes fun x hx => ?_).trans (by simp only [List.length_map, Committee.all, upTo, List.length_range', smul_eq_mul]; gcongr)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact List.length_take_le ..
theorem notes_purpose (c : Committee) : Notes gt gp (purposeT κ K wd c) (c.purpose (seen κ gt gp)) fun l => Formed p c → Kept gt gp l 1 (purposeText c) :=
  (notes_kept 1 _).mono fun _ q F => q (purpose_short F)
theorem notes_record (c : Committee) : Notes gt gp (recordT κ K wd c) (c.name (seen κ gt gp)) fun l => Formed p c → Filed gt gp l c :=
  .mono (.bind (notes_purpose c) (notes_kept 2 _)) fun _ q F => ⟨q.1 F, q.2 (by
    have := links_short F.2.2.2.2.2.1
    rw [List.length_append, Committee.purpose, length_digest]; simp only [kemBytes] at this; omega)⟩
theorem notes_valid (c : Committee) : Notes gt gp (validT κ K wd c) (c.Valid (seen κ gt gp)) fun _ => True := by
  refine .mono (.bind (notes_purpose c) (.bind (Q := fun _ => True) (.val fun _ => Val.mapM _ fun i _ => val_dig 3 _) ?_)) fun _ _ => trivial
  have e (i) (hi : i ∈ c.all) : (c.all.map fun i => (seen κ gt gp).digest 3 (c.purpose (seen κ gt gp) ++ c.linkKey i)).getD (c.all.idxOf i) [] =
      (seen κ gt gp).digest 3 (c.purpose (seen κ gt gp) ++ c.linkKey i) := by
    have lt := List.idxOf_lt_length_of_mem hi
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  have : ∀ a a' : Prop, (a ↔ a') → Notes gt gp (pure a : Tr p κ K Prop) a' fun _ => True := fun a a' k => propext k ▸ .pure a
  refine this _ _ ?_
  unfold Committee.Valid
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (forall₂_congr fun i hi => ?_)))))))
  rw [e i hi]; rfl
theorem notes_taskName (x : Task) : Notes gt gp (taskNameT κ K wd x) (x.name (seen κ gt gp)) fun _ => True :=
  .mono (.bind (.elim fun _ => .map _ (.val fun _ => val_keyName _ _)) (.bind (notes_record _) (.bind (.elim notes_record)
    (.val fun _ => val_dig _ _)))) fun _ _ => trivial
theorem notes_task {x : Task} (hx : x.target.isSome ↔ x.kind = .reshare) :
    Notes gt gp (taskT κ K wd x) (x.Valid (seen κ gt gp)) fun _ => True := by
  refine .mono (.bind (Q := fun _ => True) (notes_valid _) (.mono (.bind (Q := fun _ => True) (.elim (R := fun _ _ => True)
    (φ := fun c => c.Valid (seen κ gt gp) ∧ c.parent = x.who.name (seen κ gt gp))
    fun c => .mono (.bind (notes_valid c) (.bind (notes_record _) (.pure _))) fun _ _ => trivial) ?_) fun _ _ => trivial)) fun _ _ => trivial
  have : ∀ a a' : Prop, (a ↔ a') → Notes gt gp (pure a : Tr p κ K Prop) a' fun _ => True := fun a a' k => propext k ▸ .pure a
  refine this _ _ (and_congr_right' ((and_congr_left' ?_).trans (and_iff_right hx).symm))
  cases x.target <;> simp
theorem notes_links (l : List Committee) : Notes gt gp
    (forIn l PUnit.unit fun c _ => do let _ ← c.all.mapM fun i => noteKept κ K wd 9 (c.linkKey i); pure (ForInStep.yield PUnit.unit)) PUnit.unit
    fun k => ∀ c ∈ l, ∀ i ∈ c.all, Kept gt gp k 9 (c.linkKey i) := by
  induction l with
  | nil => exact (Notes.pure _).mono fun _ _ => nofun
  | cons c l ih =>
    rw [List.forIn_cons, LawfulMonad.bind_assoc]
    refine .mono (.bind (Q := fun k => ∀ c ∈ l, ∀ i ∈ c.all, Kept gt gp k 9 (c.linkKey i)) (.mapM c.all fun i => notes_kept 9 (c.linkKey i)) ?_)
      fun _ q => List.forall_mem_cons.2 ⟨fun i hi => q.1 i hi (by rw [Committee.linkKey, List.length_take]; simp only [kemBytes]; omega), q.2⟩
    rw [pure_bind]; exact ih

/-! ## Names as typed values -/
omit [Width] in
theorem digestOf_zeros : digestOf (zeros 64) = 0 := funext fun i => by simp only [digestOf, zeros, List.getD_replicate _ i.isLt]; rfl
theorem seen_purpose (F : Formed p c) : c.purpose (seen κ gt gp) =
    digestBytes (gt (.hash (.purpose c.label (digestOf c.origin) (digestOf c.parent) c.f c.T c.keys))) :=
  seen_digest (by simp only [raw, bytes_back F.2.1, bytes_back F.2.2.1, List.cons_append]; rfl) ⟨F.1, F.2.2.2.1, F.2.2.2.2.1,
    F.2.2.2.2.2.1.trans_lt (by norm_num), F.2.2.2.2.2.2.1⟩ (purpose_short F)
theorem seen_record {O} (V : c.Valid O) : c.name (seen κ gt gp) =
    digestBytes (gt (.hash (.record (digestOf (c.purpose (seen κ gt gp))) (c.all.map c.linkKey)))) :=
  seen_digest (by simp only [raw, Committee.purpose, bytes_back (length_digest _ _), List.cons_append, List.flatMap_def]; rfl)
    (fun k hk => let ⟨_, hi, e⟩ := List.mem_map.1 hk; e ▸ link_length V hi) (by
      have := links_short V.2.2.2.1
      rw [List.length_append, Committee.purpose, length_digest]; simp only [kemBytes] at this; omega)
theorem seen_link (u : Digest) {ek : Bytes} (he : ek.length = kemBytes) :
    (seen κ gt gp).digest 3 (digestBytes u ++ ek) = digestBytes (gt (.hash (.link u ek))) :=
  seen_digest rfl he (by simp [he, kemBytes])
theorem seen_hello (task v : Digest) {i : ℕ} (hi : i < 256) {ek : Bytes} (he : ek.length = kemBytes) :
    (seen κ gt gp).digest 12 (digestBytes task ++ byte i :: (digestBytes v ++ ek)) = digestBytes (gt (.hash (.hello task i v ek))) :=
  seen_digest (by simp [raw]) ⟨hi, he⟩ (by simp [he, kemBytes])
theorem seen_keyName (rho : Rho) (t : Vec 6 Fq) : keyName (seen κ gt gp) rho t = digestBytes (gt (.hash (.key rho t))) :=
  seen_digest rfl trivial (by rw [List.length_append, pack_length, List.length_ofFn, List.length_ofFn]; norm_num [packedLen])
theorem seen_keygen (c : Committee) (held n) : ((Job.keygen n).task c wd held).name (seen κ gt gp) =
    digestBytes (gt (.hash (.task (.keygen (byte n.1, byte n.2)) (digestOf (c.name (seen κ gt gp))) none none))) :=
  seen_digest (by
    simp only [raw, bytes_back (length_digest _ _), Job.task, Option.elim_none, List.append_nil, Committee.name]; rfl) trivial
    (by simp [Job.task, Committee.name, length_digest])
theorem seen_sign (c : Committee) (name B w) {a : Sharing} (ha : a.name.length = 64) (hB : B ≤ 64) (hw : 1 ≤ w ∧ w ≤ 8) :
    ((Job.sign name B w).task c wd (some a)).name (seen κ gt gp) = digestBytes (gt (.hash (.task (.sign (digestOf a.name) (w - 1) B)
      (digestOf (c.name (seen κ gt gp))) (some (gt (.hash (.key a.rho a.t)))) none))) :=
  seen_digest (by
    simp only [raw, bytes_back (length_digest _ _), bytes_back ha, Job.task, Option.elim_none, Option.elim_some,
      List.append_nil, Committee.name, seen_keyName, Nat.sub_add_cancel hw.1, List.append_assoc]; rfl) ⟨by omega, by omega⟩
    (by simp only [Job.task, Committee.name, keyName, Option.elim_some, Option.elim_none, List.length_append, List.length_cons,
      List.length_nil, length_digest, ha]; omega)
theorem seen_reshare (c : Committee) (name next n) {a : Sharing} (ha : a.name.length = 64) :
    ((Job.reshare name next n).task c wd (some a)).name (seen κ gt gp) = digestBytes (gt (.hash (.task (.reshare (digestOf a.name) (byte n.1, byte n.2))
      (digestOf (c.name (seen κ gt gp))) (some (gt (.hash (.key a.rho a.t)))) (some (digestOf (next.name (seen κ gt gp))))))) :=
  seen_digest (by
    simp only [raw, bytes_back (length_digest _ _), bytes_back ha, Job.task, Option.elim_some, Committee.name, seen_keyName, List.append_assoc]; rfl) trivial
    (by simp only [Job.task, Committee.name, keyName, Option.elim_some, List.length_append, List.length_cons,
      List.length_nil, length_digest, ha]; omega)
omit [Width] in
theorem calm_named' {o} (r : Record p (primitives p κ K)) : Calm o (Records.Typed.named r) := (calm_hash _).bind fun _ => .map _ (calm_hash _)
omit [Width] in
theorem calm_sound' {o} (u) (r : Record p (primitives p κ K)) (links) : Calm o (Records.Typed.sound enc u r links) :=
  .map _ (.each fun _ => .ite (calm_signedBy ..) (.pure _))
variable {r : Record p (primitives p κ K)}
theorem Seated.named {pub} (S : Seated gt gp pub c r) :
    evC gt z b (Records.Typed.named r) = (digestOf (c.purpose (seen κ gt gp)), digestOf (c.name (seen κ gt gp))) := by
  rw [seen_record S.valid, digest_back, seen_purpose S.formed, digest_back, S.eq]; rfl
/-- A valid record passes the typed check. -/
theorem Seated.sound (S : Seated gt gp z.public c r) :
    evC gt z b (Records.Typed.sound enc (digestOf (c.purpose (seen κ gt gp))) r (linkSigs κ K r.com c)) := by
  have ok := S.ok
  rw [Records.Typed.sound, evC_map, evC_each]
  refine ⟨ok, S.f ▸ S.valid.1, S.eq ▸ rec_inj S.valid S.seatable, ?_, ?_, fun l hl => ?_⟩
  · rw [S.eq] at ok ⊢; exact rec_links S.seatable ok
  · rw [S.eq] at ok ⊢; exact rec_ids S.seatable ok
  have e := (S.valid.2.2.2.2.2.2.2 _ (S.mem.1 hl)).2.2.2.2
  rw [← bytes_back (u := c.purpose (seen κ gt gp)) (length_digest _ _), seen_link _ (S.sizes (S.mem.1 hl)).2.1, ← S.keys hl] at e
  dsimp only
  rw [if_pos hl, Records.Typed.signedBy, evC_bind, evC_hash, Records.Typed.checked, linkSigs, Option.elim_some]
  split_ifs with hC
  · exact ⟨_, S.vk hl, e⟩
  · rw [S.honest hl hC] at e; exact (if_neg hC).mpr e

/-! ## Lookups -/
omit [Width] in
theorem find_both {R : α → β → Prop} {l l'} (F : List.Forall₂ R l l') {P : α → Bool} {P' : β → Bool} (h : ∀ a b, R a b → P a = P' b) :
    Option.Rel R (l.find? P) (l'.find? P') := by
  induction F with
  | nil => exact .none
  | cons r _ ih => rw [List.find?_cons, List.find?_cons, h _ _ r]; split; exacts [.some r, ih]
/-- A slot is found by its party and purpose. -/
theorem Slots.find {zs : Seeds p.N (primitives p κ K)} {σ} (S : Slots zs σ) {a : ℕ} {e} (he : σ[a]? = some e) {P} (hP : P e)
    (only : ∀ x, P x → x.1 = e.1 ∧ x.2.1 = e.2.1) : ∃ h : a < K, σ.slot P = some ⟨a, h⟩ := by
  have lt : a < K := (List.getElem?_eq_some_iff.1 he).1.trans_le S.room
  refine ⟨lt, ?_⟩
  rcases f : σ.slot P with _ | a'
  · simpa [he, hP] using List.find?_eq_none.1 f ⟨a, lt⟩ (List.mem_finRange _)
  · have := List.find?_some f
    obtain ⟨x, hx, px⟩ := of_decide_eq_true this
    exact congrArg some (Fin.ext (S.once _ _ _ hx _ he (only x px).1 (only x px).2))
namespace Mirror
variable {Ends : Rho → Prop} {v : Locks p K} {zs : Seeds p.N (primitives p κ K)} {x : Drawn.State p} (m : Mirror H E Ends gt gp v zs x d s b)
include m
theorem slot_eq (j u) : d.state.slot j u = x.slot j u := by rw [State.slot, State.slot, m.seeds.2]; rfl
theorem held_eq (a) : d.state.held a = (x.held a).map Entry.shade := by
  simp only [State.held, Desk.state, m.disk.1, m.disk.2, List.zipIdx_map, List.find?_map, Option.map_map]; rfl
theorem stored_eq (j name) : d.state.stored id j name = (x.stored (·.sharing) j name).map (Prod.map Entry.shade id) := by
  simp only [State.stored, Desk.state, m.disk.1, m.disk.2, List.zipIdx_map, List.find?_map]; rfl
theorem seeds_length : d.seeds.length = s.seeds.length ∧ x.seeds.length = s.seeds.length := by simp only [m.seeds.2, m.seeds.1, List.length_map, and_self]
/-- The slot of a party and purpose on the three sides. -/
theorem slot_some {j u a} (h : x.slot j u = some a) : ∃ e, s.seeds[a]? = some e ∧ e.1 = j ∧ digestBytes e.2.1 = u ∧
    d.seeds[a]? = some (j, u, (show Bytes from e.2.2.2)) := by
  obtain ⟨lt, e, -⟩ := List.idxOf?_eq_some_iff.1 h
  have lt' : a < s.seeds.length := m.seeds_length.2 ▸ lt
  simp only [m.seeds.2, m.seeds.1, List.getElem_map, Prod.mk.injEq] at e
  exact ⟨_, List.getElem?_eq_getElem lt', e.1, e.2, by rw [m.seeds.1, List.getElem?_map, List.getElem?_eq_getElem lt', ← e.1, ← e.2]; rfl⟩
theorem slot_none {j u} (h : x.slot j (digestBytes u) = none) : ∀ e ∈ s.seeds, ¬ (e.1 = j ∧ e.2.1 = u) := fun e he ⟨a, b⟩ =>
  List.idxOf?_eq_none_iff.1 h (by rw [m.seeds.2, m.seeds.1, List.map_map]; exact List.mem_map.2 ⟨e, he, by rw [← a, ← b]; rfl⟩)
theorem twin_of {h} (hh : h ∈ x.disk) : ∃ k ∈ s.disk, Ends k.1.rho ∧ ShareMirror gt gp zs.public s.seeds h k := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hh
  have lt' := m.shares.length_eq ▸ lt
  have := List.mem_filter.1 (List.getElem_mem lt')
  exact ⟨_, this.1, of_decide_eq_true this.2, m.shares.get lt lt'⟩
/-- Typed shares with one name have one key. -/
theorem same_key (t : d.twin = false) {a a'} (ha : a ∈ s.disk) (ha' : a' ∈ s.disk) (e : a.1.name = a'.1.name) :
    a.1.rho = a'.1.rho ∧ a.1.t = a'.1.t := by
  obtain ⟨k, u, hu, n⟩ := m.kept.1 a ha
  obtain ⟨k', u', hu', n'⟩ := m.kept.1 a' ha'
  have e₁ := (List.append_inj (List.cons.inj (m.kept.2 t _ n _ n' (congrArg digestBytes e))).2 (hu.trans hu'.symm)).2
  have e₂ := List.append_inj (List.cons.inj (m.kept.2 t _ k _ k' e₁)).2 (by simp only [List.length_ofFn])
  exact ⟨List.ofFn_injective e₂.1, List.ofFn_injective (pack_inj.1 e₂.2)⟩
/-- Shares with one name are shares of one sharing. -/
theorem same_sharing (t : d.twin = false) {h h'} (hh : h ∈ x.disk) (hh' : h' ∈ x.disk) (e : h.held.sharing.name = h'.held.sharing.name) :
    h.held.sharing = h'.held.sharing := by
  obtain ⟨k, hk, -, S⟩ := m.twin_of hh
  obtain ⟨k', hk', -, S'⟩ := m.twin_of hh'
  rw [S.key.1, S'.key.1] at e ⊢
  have := m.same_key t hk hk' (digestBytes_inj.1 e)
  rw [this.1, this.2, digestBytes_inj.1 e]
/-- The typed lookup by party and name finds the twin of a share that is not erased. -/
theorem found (t : d.twin = false) {i h} (hi : x.disk[i]? = some h) (live : i ∉ x.gone) :
    ∃ k, s.stored h.party (digestOf h.held.sharing.name) = some k ∧ k ∈ s.disk ∧ Ends k.1.rho ∧ ShareMirror gt gp zs.public s.seeds h k := by
  obtain ⟨k₀, hk₀, e₀, S₀⟩ := m.twin_of (List.mem_of_getElem? hi)
  have nm : digestOf h.held.sharing.name = k₀.1.name := by rw [S₀.key.1, digest_back]
  have first : x.disk.find? (fun y => y.party = h.party ∧ y.held.sharing.name = h.held.sharing.name) = some h := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    exact List.find?_eq_some_iff_getElem.2 ⟨by simp, i, lt, rfl, fun k hk => by
      simpa [-not_and, not_and_or, ← imp_iff_not_or] using m.once i _ hi live k hk _ (List.getElem?_eq_getElem (hk.trans lt))⟩
  have := find_both m.shares (P := fun y => y.party = h.party ∧ y.held.sharing.name = h.held.sharing.name)
    (P' := fun y => y.1.party = h.party ∧ y.1.name = k₀.1.name) fun y k S => by
      rw [S.party.1, S.key.1, S₀.key.1]; simp only [digestBytes_inj]
  rw [first, List.find?_filter] at this
  generalize hk : s.disk.find? _ = o at this
  cases this
  rename_i k S
  have pk := List.find?_some hk
  simp only [decide_eq_true_eq] at pk
  refine ⟨k, Eq.trans ?_ hk, List.mem_of_find?_eq_some hk, pk.1, S⟩
  rw [Records.Typed.State.stored, nm]
  refine List.find?_congr fun y hy => ?_
  simp only [decide_eq_true_eq, decide_eq_decide, iff_and_self]
  exact fun q => (m.same_key t hy hk₀ q.2).1 ▸ e₀
end Mirror
omit [Width] in
theorem held_some {σ Held : Type} {x : State p σ Held} {a h} (e : x.held a = some h) : ∃ i, x.disk[i]? = some h ∧ i ∉ x.gone ∧ h.slot = a := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have := List.find?_some hy
  replace := of_decide_eq_true this
  exact ⟨y.2, List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hy), this.2, this.1⟩
omit [Width] in
theorem stored_some {σ Held : Type} {x : State p σ Held} {f j name y} (e : x.stored f j name = some y) :
    x.disk[y.2]? = some y.1 ∧ y.2 ∉ x.gone ∧ y.1.party = j ∧ (f y.1.held).name = name := by
  have := List.find?_some e
  replace := of_decide_eq_true this
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e), this.2.2, this.1, this.2.1⟩
/-- Records with one name have one written form, unless two kept texts have one digest. -/
theorem sheet_of_name {l c'} (D : Distinct l) (f : Filed gt gp l c) (f' : Filed gt gp l c') (F : Formed p c) (F' : Formed p c')
    (V : c.Valid (seen κ gt gp)) (V' : c'.Valid (seen κ gt gp)) (e : c.name (seen κ gt gp) = c'.name (seen κ gt gp)) : sheet (p := p) κ K c = sheet κ K c' := by
  have e₂ := List.append_inj (List.cons.inj (D _ f.2 _ f'.2 e)).2 ((length_digest _ _).trans (length_digest _ _).symm)
  exact sheet_eq F F' V V' (List.cons.inj (D _ f.1 _ f'.1 e₂.1)).2 e₂.2
end Gyre.Party.Many
