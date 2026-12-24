import Sylvanite.Proof.Math.Passwords.RaidSyncParty
/-! The two modes of the raid under fixed functions: second steps and theft. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Sync
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ isOwn Cfg Net Waiting Opened Web Record enrol verify rekey start readMsg enrolled verified)
open Harden.Sync (read_bytes read_ok bytes_ok)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {α β γ δ : Type}
  {ω : Fns O fun _ : ℕ => Block} {shape : Bytes → Option Shape} {I : Idx}

namespace PX
variable {Ψ : Except Err α → Except Err β → Uc.Fn × Aux → Idx → Prop} {s : St2 ef ob blank X}
theorem leftOk {c : Pt γ} {a L} {k : γ → Pt α} {c' : Pt β} (d : Det ef ob blank hard S X ver π ω false c (.ok a) L)
    (h : ∀ t : St2 ef ob blank X, Ext s.1.2.2 t.1.2.2 → (∀ x ∈ L, Lg ω t.1.2.2.2 x) →
      PX ef ob blank hard S X ver π ω I Ψ (k a).run c'.run t) : PX ef ob blank hard S X ver π ω I Ψ (c >>= k).run c'.run s := left d h
theorem rightOk {c' : Pt γ} {a L} {k : γ → Pt β} {c : Pt α} (d : Det ef ob blank hard S X ver π ω true c' (.ok a) L)
    (h : PX ef ob blank hard S X ver π ω I Ψ c.run (k a).run s) : PX ef ob blank hard S X ver π ω I Ψ c.run (c' >>= k).run s := right d h
theorem skip {c' : Pt γ} (a) {k : γ → Pt β} {c : Pt α} (e : c' = Pure.pure a)
    (h : PX ef ob blank hard S X ver π ω I Ψ c.run (k a).run s) : PX ef ob blank hard S X ver π ω I Ψ c.run (c' >>= k).run s := e ▸ h
end PX
theorem discard_bind (c : Pt α) (k : Unit → Pt β) : discard c >>= k = c >>= fun _ => k () := bind_map_left ..

variable (ob hard ω) in
def keyOf (r : Record) (tag x : Bytes) (ι : Index) : Bytes :=
  rwF (fH ω) hard r.stretch r.kref tag x (ob (fP ω (ι, tag, x)))

variable (ob hard ω) in
/-- Record number `i` and its counterpart, which differs at most in the envelope. -/
structure MadeR (t : Uc.Fn × Aux) (I : Idx) (i : ℕ) (m m' : Made) : Prop where
  eq : m' = { m with record := m'.record }
  len : m.secret.length = 32
  ex : ∃ (r : Record) (e : Bytes) (ι : Index) (k : ℕ), r.bytes = .ok m.record ∧ Record.read.all m.record = .ok r ∧
    Record.read.all m'.record = .ok { r with envelope := e } ∧ r.kref = m.kref ∧
    tag "harden" m.tenant r.handle = .ok m.tag ∧ I[i]? = some (code ι, k) ∧
    (m.rogue = false → ∃ j, t.1.owner m.kref = some j ∧ ι = .own j) ∧
    ((ι, m.tag, t.2.x), ob (fP ω (ι, m.tag, t.2.x))) ∈ t.2.plog ∧
    Lg ω t.2 (rwStr (fH ω) hard r.stretch r.kref m.tag t.2.x (ob (fP ω (ι, m.tag, t.2.x)))) ∧
    Lg ω t.2 (frame "envelope tag" [keyOf ob hard ω r m.tag t.2.x ι, r.envelope.take 64, str "harden", m.account]) ∧
    r.envelope = encloseF (fH ω) (keyOf ob hard ω r m.tag t.2.x ι) [str "harden", m.account] m.secret (first 32 (ω (.inr k)))
omit [Fintype O] [Nonempty O] in
theorem MadeR.ext {a b I J i m m'} (e : Ext a b) (p : I <+: J) (h : MadeR ob hard ω a I i m m') : MadeR ob hard ω b J i m m' := by
  obtain ⟨h₁, h₂, r, e', ι, k, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, l₁, l₂⟩ := h
  rw [← e.x] at k₈ k₉ l₁ l₂
  obtain ⟨_, rfl⟩ := p
  exact ⟨h₁, h₂, r, e', ι, k, k₁, k₂, k₃, k₄, k₅,
    by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k₆).1, k₆],
    fun x => (k₇ x).imp fun _ y => ⟨e.owner y.1, y.2⟩, e.plog k₈, e.hlog k₉, e.hlog l₁, l₂⟩

/-- Unless the adversary holds the key, the reply is honest or outputs are verified under an honest key. -/
def Reply (shape : Bytes → Option Shape) (ver : Bool) (f : Uc.Fn) (kref tenant msg resp : Bytes) (rogue : Bool) : Prop :=
  rogue = false → Honest shape f tenant msg resp ∨ ver ∧ ∃ i, f.owner kref = some i

theorem agree_ready {tenant msg p resp rogue} (s : St2 ef ob blank X) (h : Ready shape tenant msg s.1.2.2.1 p)
    (hr : Reply shape ver s.1.2.2.1 p.record.kref tenant msg resp rogue) :
    PP ef ob blank hard S X ver π ω I (fun y y' t => Val ob ω t.2 p.tag p.x
      (fun ι => rogue = false → ∃ j, t.1.owner p.record.kref = some j ∧ ι = .own j) y y') (agree p.states resp) (agree p.states resp) s := by
  obtain ⟨sh, qs, es, em, rn⟩ := h.runs
  cases rogue with
  | true => exact (agree_pair none _ _ _ s rn nofun).mono fun _ _ _ _ _ ⟨ι, a, b, c, _⟩ => ⟨ι, a, b, c, nofun⟩
  | false =>
    obtain ⟨i, hi, k⟩ : ∃ i, s.1.2.2.1.owner p.record.kref = some i ∧ (ver ∨ Served s.1.2.2.1 i p.tag sh.resp qs resp) := by
      rcases hr rfl with hr | ⟨a, i, hi⟩
      · obtain ⟨i, rs, hi, rfl, k⟩ := hr _ _ _ _ _ em h.tag es
        exact ⟨i, hi, .inr (served_of k)⟩
      · exact ⟨i, hi, .inl a⟩
    exact (agree_pair (some i) _ _ _ s rn (by rintro _ ⟨⟩; exact ⟨hi, k⟩)).mono
      fun _ _ _ e _ ⟨ι, a, b, c, d⟩ => ⟨ι, a, b, c, fun _ => ⟨i, e.owner hi, d i rfl⟩⟩

/-- The nonce on the left, the note of the record on the right. -/
theorem made_pair (y) (s : St2 ef ob blank X) (h : s.1.2.2.2.second) :
    PX ef ob blank hard S X ver π ω I (fun a _ _ J => ∃ k, a = first 32 (ω (.inr k)) ∧ J = I ++ [(y, k)])
      (aq (.rand 32)) (aq (.oprf (.finalize (.inr (.made y)) []))) s := by
  refine PX.of_lift (q := .rand 32) (q' := .oprf (.finalize (.inr (.made y)) [])) fun u v => ?_
  obtain ⟨⟨l, t, f, a⟩, w⟩ := s
  dsimp only [reT]
  simp only [tcall]
  rw [if_pos ⟨h, by decide⟩, run_map]
  erw [run_nonce, PMF.pure_map]
  exact .pure (.inr ⟨(u, v, I ++ [(y, a.ctr)]), rfl, rfl, a.ctr, rfl, rfl⟩)

theorem enrolled_pair {tenant msg p e secret resp rogue} (s : St2 ef ob blank X) (h : Ready shape tenant msg s.1.2.2.1 p)
    (hr : Reply shape ver s.1.2.2.1 p.record.kref tenant msg resp rogue) (he : e.length = num(64 + digestBytes)) (hx : p.x = s.1.2.2.2.x)
    (hs : secret.length = 32) (h2 : s.1.2.2.2.second) :
    PX ef ob blank hard S X ver π ω I (fun r r' t J => match r, r' with
        | .error a, .error b => a = b ∧ J = I
        | .ok a, .ok b => (∃ y, J = I ++ [y]) ∧ MadeR ob hard ω t J I.length
          ⟨tenant, p.account, p.record.kref, p.tag, a, secret, rogue⟩ ⟨tenant, p.account, p.record.kref, p.tag, b, secret, rogue⟩
        | _, _ => False)
      (enrolled p secret resp).run (enrolledS (withEnv p e) resp).run s := by
  simp only [enrolled, Waiting.rw, enrolledS, enclose, bind_assoc, pure_bind]
  refine (agree_ready s h hr).bindX (fun _ _ => ⟨rfl, rfl⟩) ?_
  rintro _ _ t x - ⟨ι, rfl, rfl, m, o⟩
  obtain ⟨b', hb'⟩ := bytes_ok (withEnv p e).record h.kref
  refine PX.leftOk (Det.rw _ _ _ _ _) fun t' x' l => ?_
  rw [hb']
  refine PX.bind (k := fun a => ExceptT.run (_ : Pt Bytes)) (k' := fun _ => ExceptT.run (Pure.pure b' : Pt Bytes))
    (made_pair (code ι) t' (x'.second.trans (x.second.trans h2))) ?_
  rintro _ _ u _ y - ⟨k, rfl, rfl⟩
  refine PX.leftOk (Det.mask _ _ _) fun u' y' _ => PX.leftOk (Det.hash _ _ _) fun w z l' => ?_
  have X' := x'.trans (y.trans (y'.trans z))
  have ex : w.1.2.2.2.x = p.x := X'.x.trans (x.x.trans hx.symm)
  set K := keyOf ob hard ω p.record p.tag p.x ι
  set n := first 32 (ω (.inr k))
  have hn : n.length = 32 := first_length (by decide) _
  obtain ⟨b, hb⟩ := bytes_ok (withEnv p (encloseF (fH ω) K [str "harden", p.account] secret n)).record h.kref
  change PX ef ob blank hard S X ver π ω _ _ (lift (withEnv p (encloseF (fH ω) K [str "harden", p.account] secret n)).record.bytes : Pt _).run _ _
  rw [hb]
  refine PX.pure ⟨⟨_, rfl⟩, rfl, hs, _, e, ι, k, hb,
    read_bytes h.handle h.ok ((length_encloseF ..).trans (by omega)) hb, read_bytes h.handle h.ok he hb', rfl, h.tag,
    by simp, fun r => (o r).imp fun _ a => ⟨X'.owner a.1, a.2⟩, ?_, ?_, ?_, ?_⟩ <;> rw [ex]
  · exact X'.plog m
  · exact (y.trans (y'.trans z)).hlog (l _ (.head _))
  · have := l' _ (.head _)
    rwa [show (withEnv p (encloseF (fH ω) K [str "harden", p.account] secret n)).record.envelope.take 64 =
      n ++ maskF (fH ω) "envelope pad" [K, n] secret from List.take_left' (by simp [hn, hs])]
  · rfl

/-- What the checks leave for a later move. -/
def Fit (x : Bytes) (o : Opened) : Prop := o.secret.length = 32 ∧ o.handle.length = 32 ∧ ∀ y ∈ o.stale, y = x

theorem cell_at {r : Record} {tag j} (h : r.stretch.ok) (z : Z) (s : St2 ef ob blank X) (hb : ¬ s.1.2.2.2.Bad)
    (o : s.1.2.2.1.owner r.kref = some j) (hu : (j, tag) ∈ s.1.2.2.2.used) (u v) :
    (cell (r.kref, tag, ⟨_, h⟩, hashF (fH ω) 32 "salt" [r.kref, tag]) z : Pt _).exec (pc ef ob blank hard S X ver π ω true) (re2 s (u, v, I)) =
      PMF.pure (.ok (hashF (fH ω) 136 (if z.1 then "envelope tag" else "envelope pad")
        (keyOf ob hard ω r tag s.1.2.2.2.x (.own j) :: z.2)), re2 s (u, v, I)) := by
  obtain ⟨⟨l, t, f, a⟩, w⟩ := s
  have : ¬ (a.spent = true ∨ (j, tag) ∉ a.used) := fun e => e.elim (fun e => hb (.inr e)) fun e => e hu
  rw [cell, exec_bind, sym, exec_call]
  dsimp only [re2, reT]
  simp only [pc, compose, tcall, show f.owner r.kref = some j from o]
  erw [if_neg this, run_map, run_cell]
  simp only [PMF.pure_map, PMF.pure_bind]
  rfl

theorem Det.nameOf {r : Record} (h : r.stretch.ok) (tag) : Det ef ob blank hard S X ver π ω true (nameOf r tag)
    (.ok (r.kref, tag, ⟨_, h⟩, hashF (fH ω) 32 "salt" [r.kref, tag])) [] :=
  ((Det.hash _ _ _).bind (L' := []) (by rw [dif_pos h]; exact .lift _)).sub (List.nil_subset _)

omit [Fintype O] [Nonempty O] in
theorem take_hash (l fs) : (hashF (fH ω) 136 l fs).take num(digestBytes) = hashF (fH ω) num(digestBytes) l fs := by simp [hashF, first, List.take_take]

theorem named_pair {tenant msg p resp} (stale) (s : St2 ef ob blank X) (h : Ready shape tenant msg s.1.2.2.1 p)
    (hr : Reply shape ver s.1.2.2.1 p.record.kref tenant msg resp false) (hx : p.x = s.1.2.2.2.x)
    (hu : ∀ j, s.1.2.2.1.owner p.record.kref = some j → (j, p.tag) ∈ s.1.2.2.2.used)
    (ho : s.1.2.2.1.owner p.record.kref ≠ none) :
    PP ef ob blank hard S X ver π ω I (fun o o' t => o = o' ∧ Fit t.2.x o) (verified p stale resp) (namedS true p stale resp) s := by
  simp only [verified, Waiting.rw, namedS, discard_bind, bind_assoc]
  refine (agree_ready s h hr).bind ?_
  rintro _ _ t x - ⟨ι, rfl, rfl, -, o⟩
  obtain ⟨j, hj, rfl⟩ := o rfl
  obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 ho
  cases hj.symm.trans (x.owner hj')
  refine PX.leftOk (Det.rw _ _ _ _ _) fun _ x₁ _ => PX.left (Det.disclose _ _ h.env) fun u x₂ _ => PX.good fun g => ?_
  have X' := x.trans (x₁.trans x₂)
  have ex : u.1.2.2.2.x = p.x := X'.x.trans hx.symm
  have c := fun z => cell_at (I := I) (ver := ver) (S := S) (π := π) (hard := hard) (ω := ω) h.ok z u g (X'.owner hj') (X'.used (hu _ hj'))
  rw [ex] at c
  refine PX.skip () rfl (PX.rightOk (Det.nameOf h.ok _) (PX.skip () (by rw [decide_eq_true h.env]; rfl) (PX.rightAt (c _) ?_)))
  simp only [if_true, take_hash, discloseF, h.env, true_and]
  unfold keyOf at c ⊢
  by_cases e : hashF (fH ω) num(digestBytes) "envelope tag" [rwF (fH ω) hard p.record.stretch p.record.kref p.tag p.x (ob (fP ω (.own j, p.tag, p.x))),
    p.record.envelope.take 64, str "harden", p.account] = p.record.envelope.drop 64
  · rw [if_pos e]
    refine PX.skip () (by rw [decide_eq_true e]; rfl) (PX.rightAt (c _) ?_)
    rw [maskF_short _ (by simp [h.env]) (by simp)]
    refine PX.pure ⟨rfl, rfl, ?_, h.handle, fun y m => by rw [ex]; cases stale <;> cases m; rfl⟩
    simp [xor_length, h.env, length_hashF]
  · rw [if_neg e, decide_eq_false e]; exact PP.throw _

theorem decoy_pair {tenant msg p resp} (stale) (s : St2 ef ob blank X) (h : Ready shape tenant msg s.1.2.2.1 p)
    (hz : p.record.envelope = List.replicate num(64 + digestBytes) 0) :
    PP ef ob blank hard S X ver π ω I (fun o o' t => o = o' ∧ Fit t.2.x o) (verified p stale resp) (namedS false p stale resp) s := by
  simp only [verified, Waiting.rw, namedS, discard_bind, bind_assoc]
  refine (agree_ready (rogue := true) s h nofun).bind ?_
  rintro _ _ t x - ⟨ι, rfl, rfl, -, -⟩
  refine PX.leftOk (Det.rw _ _ _ _ _) fun _ x₁ _ => PX.left (Det.disclose _ _ h.env) fun u x₂ l => ?_
  refine PX.good fun g => ?_
  rw [discloseF, if_neg fun e => g (.inl (.inr (.inr ⟨_, l _ (.head _), e.2.trans (by rw [hz]; rfl)⟩)))]
  exact PP.throw _

theorem own_pair {tenant msg p e resp i m m'} (hidden stale) (s : St2 ef ob blank X) (h : Ready shape tenant msg s.1.2.2.1 p)
    (hm : MadeR ob hard ω s.1.2.2 I i m m') (hp : Record.read.all m.record = .ok p.record) (ha : p.account = m.account)
    (ht : tenant = m.tenant) (hx : hidden = true → p.x = s.1.2.2.2.x) :
    PP ef ob blank hard S X ver π ω I (fun o o' t => o = o' ∧ Fit t.2.x o) (verified p stale resp)
      (ownS i hidden m.secret (withEnv p e) stale resp) s := by
  simp only [verified, Waiting.rw, ownS, discard_bind, bind_assoc]
  refine (agree_ready (rogue := true) s h nofun).bind ?_
  rintro _ _ t x - ⟨ι, rfl, rfl, m₀, -⟩
  refine PX.leftOk (Det.rw _ _ _ _ _) fun _ x₁ l₁ => PX.left (Det.disclose _ _ h.env) fun u x₂ l₂ => PX.good fun g => ?_
  have X' := x.trans (x₁.trans x₂)
  obtain ⟨-, hs, r, _, ι', k, -, k₂, -, -, k₅, k₆, -, k₈, k₉, n₁, n₂⟩ := hm.ext X' List.prefix_rfl
  cases k₂.symm.trans hp
  have tg : m.tag = p.tag := Except.ok.inj (k₅.symm.trans (ht ▸ h.tag))
  rw [tg, ← ha] at n₁ n₂
  rw [tg] at k₈ k₉
  have sm : ∀ a b, (sym (.same i (if hidden then none else some p.x) (code ι)) : Pt _).exec (pc ef ob blank hard S X ver π ω true) (re2 u (a, b, I)) =
      PMF.pure (.ok (if p.x = u.1.2.2.2.x ∧ ι' = ι then some [] else none), re2 u (a, b, I)) := fun a b => by
    rw [sym, exec_call]
    simp only [pc, compose, tcall, re2, reT, Aux.re, k₆, Option.map_some, Option.some.injEq, code_inj.eq_iff]
    erw [run_pure, PMF.pure_map, PMF.pure_map]
    have : ((if hidden then none else some p.x : Option Bytes).all (· = u.1.2.2.2.x)) ↔ p.x = u.1.2.2.2.x := by
      cases hidden
      · simp
      · simpa using (hx rfl).trans X'.x.symm
    exact congrArg (fun z => PMF.pure (Except.ok z, _)) (if_congr (and_congr this Iff.rfl) rfl rfl)
  refine PX.rightAt sm ?_
  by_cases c : p.x = u.1.2.2.2.x ∧ ι' = ι
  · rw [if_pos c]
    obtain ⟨c, rfl⟩ := c
    rw [← c] at n₂
    have hn : (first 32 (ω (.inr k))).length = 32 := first_length (by decide) _
    have := discloseF_encloseF (fH ω) (keyOf ob hard ω p.record p.tag p.x ι') [str "harden", p.account] hs hn
    rw [← n₂] at this
    erw [this]
    exact PX.pure ⟨rfl, rfl, hs, h.handle, fun y m => by rw [← c]; cases stale <;> cases m; rfl⟩
  · rw [if_neg c, discloseF, if_neg fun d => g (.inl ?_)]
    · exact PP.throw _
    have l₁ := x₂.hlog (l₁ _ (.head _))
    have m₀ := (x₁.trans x₂).plog m₀
    by_cases a : rwStr (fH ω) hard p.record.stretch p.record.kref p.tag p.x (ob (fP ω (ι, p.tag, p.x))) =
      rwStr (fH ω) hard p.record.stretch p.record.kref p.tag u.1.2.2.2.x (ob (fP ω (ι', p.tag, u.1.2.2.2.x)))
    · have a := frame_same.1 a
      simp only [List.cons.injEq, true_and] at a
      exact .inr (.inl ⟨_, m₀, _, k₈, fun e => c ⟨a.1, (congrArg Prod.fst e).symm⟩, a.2.1⟩)
    by_cases b : keyOf ob hard ω p.record p.tag p.x ι = keyOf ob hard ω p.record p.tag u.1.2.2.2.x ι'
    · exact Lg.clash l₁ k₉ a b
    refine Lg.clash (l₂ _ (.head _)) n₁ (fun e => b (List.cons.inj (frame_same.1 e)).1) (d.2.trans ?_)
    have hn : (first 32 (ω (.inr k))).length = 32 := first_length (by decide) _
    have := discloseF_encloseF (fH ω) (keyOf ob hard ω p.record p.tag u.1.2.2.2.x ι') [str "harden", p.account] hs hn
    rw [← n₂, discloseF] at this
    split_ifs at this with f
    exact f.2.symm

theorem stolen_pair {i m m'} (s : St2 ef ob blank X) (hm : MadeR ob hard ω s.1.2.2 I i m m') (hr : m.rogue = false)
    (hu : ∀ j, s.1.2.2.1.owner m.kref = some j → (j, m.tag) ∈ s.1.2.2.2.used) :
    PP ef ob blank hard S X ver π ω I (fun a b _ => a = b) (Pure.pure m.record) (stolenS i m') s := PX.good fun g => by
  obtain ⟨e₀, hs, r, e, ι, k, k₁, k₂, k₃, k₄, -, k₆, k₇, -, -, -, n₂⟩ := hm
  obtain ⟨j, hj, rfl⟩ := k₇ hr
  have ok := (read_ok k₂).2.1
  have c := fun z => cell_at (I := I) (ver := ver) (S := S) (π := π) (hard := hard) (ω := ω) ok z s g (k₄ ▸ hj) (hu _ hj)
  have nn : ∀ a b, (sym (.nonce i m.kref) : Pt _).exec (pc ef ob blank hard S X ver π ω true) (re2 s (a, b, I)) =
      PMF.pure (.ok (some (first 32 (ω (.inr k)))), re2 s (a, b, I)) := fun a b => by
    rw [sym, exec_call]
    simp only [pc, compose, tcall, re2, reT, Aux.re, k₆, hj, if_true, run_map]
    erw [run_nonce]
    simp only [PMF.pure_map]
  rw [stolenS, k₃, e₀]
  refine PX.skip _ rfl (PX.rightOk (Det.nameOf (r := { r with envelope := e }) ok _) (PX.rightAt nn
    (PX.skip _ rfl (PX.rightAt (c _) (PX.rightAt (c _) ?_)))))
  have : ∀ k n, xor m.secret (hashF (fH ω) 136 "envelope pad" [k, n, le64 0]) = maskF (fH ω) "envelope pad" [k, n] m.secret :=
    fun k n => by rw [maskF_short _ (by omega) (by omega)]; rfl
  simp only [Bool.false_eq_true, if_false, if_true, this, take_hash]
  unfold encloseF at n₂
  dsimp only at n₂
  rw [← n₂]
  erw [k₁]
  exact PX.pure ⟨rfl, rfl⟩

end Sylvanite.Pw.Raid.Sync
