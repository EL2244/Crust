import Sylvanite.Proof.Math.Passwords.RaidSyncCall
import Sylvanite.Proof.Math.Passwords.HardenSyncParty
/-! The two modes of the raid under fixed functions: the parties' programs. -/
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
abbrev Pt := Party ℕ St' ℕ

/-! ### Deterministic steps, and the logic for pairs of party programs -/

def setH (s : St2 ef ob blank X) (h : List (Bytes × Block)) : St2 ef ob blank X :=
  ((s.1.1, s.1.2.1, s.1.2.2.1, { s.1.2.2.2 with hlog := h }), s.2)

variable (ef ob blank hard S X ver π ω) in
/-- The program has the result `r`, and logs at least the strings `L`. -/
def Det (sym : Bool) (c : Pt α) (r : Except Err α) (L : List Bytes) : Prop :=
  ∀ s, ∃ h, c.exec (pc ef ob blank hard S X ver π ω sym) s = PMF.pure (r, setH s h) ∧ s.1.2.2.2.hlog ⊆ h ∧
    ∀ x ∈ L, (domain ++ x, fH ω x) ∈ h

namespace Det
variable {sym : Bool} {c : Pt α} {L L' : List Bytes}
theorem lift (r : Except Err α) : Det ef ob blank hard S X ver π ω sym (lift r) r [] := fun _ => ⟨_, rfl, fun _ => id, nofun⟩
theorem bind {a r} {k : α → Pt β} (h : Det ef ob blank hard S X ver π ω sym c (.ok a) L) (h' : Det ef ob blank hard S X ver π ω sym (k a) r L') :
    Det ef ob blank hard S X ver π ω sym (c >>= k) r (L ++ L') := fun s => by
  obtain ⟨u, e, m, l⟩ := h s
  obtain ⟨v, e', m', l'⟩ := h' (setH s u)
  exact ⟨v, (exec_bind_ok _ _ e k).trans e', fun _ x => m' (m x),
    fun x y => (List.mem_append.1 y).elim (fun y => m' (l x y)) (l' x)⟩
theorem sub {r} (h : Det ef ob blank hard S X ver π ω sym c r L) (e : L' ⊆ L) : Det ef ob blank hard S X ver π ω sym c r L' :=
  fun s => (h s).imp fun _ k => ⟨k.1, k.2.1, fun x m => k.2.2 x (e m)⟩
theorem hash (n l fs) : Det ef ob blank hard S X ver π ω sym (hash n l fs) (.ok (hashF (fH ω) n l fs)) [frame l fs] := fun ⟨⟨_, _, _, a⟩, u⟩ =>
  ⟨(domain ++ frame l fs, fH ω (frame l fs)) :: a.hlog, by
    rw [Pw.hash, exec_map, exec_call]
    simp only [pc, compose, tcall, run_map, run_blk, PMF.pure_map]; rfl, List.subset_cons_self .., by simp⟩
theorem hardc (c a y) : Det ef ob blank hard S X ver π ω sym (call (.hard c a y)) (.ok (hard c a y)) [] := fun s =>
  ⟨_, by rw [exec_call]; simp only [pc, compose, tcall]; erw [run_pure, PMF.pure_map, PMF.pure_map]; rfl, fun _ => id, nofun⟩
theorem mapM {ι} {c : ι → Pt α} {g : ι → α} (h : ∀ i, Det ef ob blank hard S X ver π ω sym (c i) (.ok (g i)) []) (l : List ι) :
    Det ef ob blank hard S X ver π ω sym (l.mapM c) (.ok (l.map g)) [] := by
  induction l with
  | nil => exact lift _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (ih.bind (lift _))
theorem mask (l fs d) : Det ef ob blank hard S X ver π ω sym (mask l fs d) (.ok (maskF (fH ω) l fs d)) [] :=
  (mapM (fun _ => (hash _ _ _).sub (List.nil_subset _)) _).bind (lift _)
end Det

def rwStr (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) (c : Stretch) (kref tag x y : Bytes) : Bytes :=
  frame "rw" [kref, tag, c.bytes, hashF f 32 "salt" [kref, tag], x, y, hard c (hashF f 32 "salt" [kref, tag]) y]
theorem Det.rw {sym} (c k tg x y) : Det ef ob blank hard S X ver π ω sym (Pw.rw c k tg x y) (.ok (rwF (fH ω) hard c k tg x y))
    [rwStr (fH ω) hard c k tg x y] :=
  ((Det.hash _ _ _).bind ((Det.hardc _ _ _).bind (Det.hash _ _ _))).sub (by simp [rwStr])
theorem Det.disclose {sym} (k c) {e : Bytes} (he : e.length = num(64 + digestBytes)) : Det ef ob blank hard S X ver π ω sym (disclose k c e)
    (discloseF (fH ω) k c e) [frame "envelope tag" (k :: e.take 64 :: c)] := by
  have a : Det ef ob blank hard S X ver π ω sym (check .denied (e.length = num(64 + digestBytes))) (.ok ()) [] := by rw [decide_eq_true he]; exact .lift _
  refine (a.bind ((Det.hash _ _ _).bind (L' := []) ?_)).sub (by simp)
  by_cases b : hashF (fH ω) num(digestBytes) "envelope tag" (k :: e.take 64 :: c) = e.drop 64
  · rw [discloseF, if_pos ⟨he, b⟩, decide_eq_true b]; exact Det.mask _ _ _
  · rw [discloseF, if_neg fun x => b x.2, decide_eq_false b]; exact .lift _

namespace PX
variable {Ψ : Except Err α → Except Err β → Uc.Fn × Aux → Idx → Prop} {s : St2 ef ob blank X}
theorem left {c : Pt γ} {r L} {k : γ → Pt α} {c' : Pt β} (d : Det ef ob blank hard S X ver π ω false c r L)
    (h : ∀ t : St2 ef ob blank X, Ext s.1.2.2 t.1.2.2 → (∀ x ∈ L, Lg ω t.1.2.2.2 x) →
      PX ef ob blank hard S X ver π ω I Ψ (lift r >>= k).run c'.run t) : PX ef ob blank hard S X ver π ω I Ψ (c >>= k).run c'.run s := fun u v => by
  obtain ⟨g, e, m, l⟩ := d s
  have x : Ext s.1.2.2 (setH s g).1.2.2 := .aux _ rfl rfl (fun _ => id) m (fun _ => id) id
  have : (c >>= k).exec (pc ef ob blank hard S X ver π ω false) s = (lift r >>= k).exec (pc ef ob blank hard S X ver π ω false) (setH s g) := by
    rw [exec_bind, e, PMF.pure_bind]; cases r <;> rfl
  unfold Party.exec at this
  rw [this]
  exact (h _ x l u v).mono (fun _ _ k => k.imp_right fun ⟨e, a, b, y, z⟩ => ⟨e, a, b, x.trans y, z⟩) le_rfl
theorem right {c' : Pt γ} {r L} {k : γ → Pt β} {c : Pt α} (d : Det ef ob blank hard S X ver π ω true c' r L)
    (h : PX ef ob blank hard S X ver π ω I Ψ c.run (lift r >>= k).run s) : PX ef ob blank hard S X ver π ω I Ψ c.run (c' >>= k).run s := fun u v => by
  obtain ⟨g, e, -, -⟩ := d (re2 s (u, v, I))
  have : (c' >>= k).exec (pc ef ob blank hard S X ver π ω true) (re2 s (u, v, I)) = (lift r >>= k).exec (pc ef ob blank hard S X ver π ω true) (re2 s (g, v, I)) := by
    rw [exec_bind, e, PMF.pure_bind]; cases r <;> rfl
  unfold Party.exec at this
  rw [this]
  exact h g v
theorem rightAt {c' : Pt γ} {a} {k : γ → Pt β} {c : Pt α}
    (d : ∀ u v, c'.exec (pc ef ob blank hard S X ver π ω true) (re2 s (u, v, I)) = PMF.pure (.ok a, re2 s (u, v, I)))
    (h : PX ef ob blank hard S X ver π ω I Ψ c.run (k a).run s) : PX ef ob blank hard S X ver π ω I Ψ c.run (c' >>= k).run s := fun u v => by
  have := exec_bind_ok _ _ (d u v) k
  unfold Party.exec at this
  rw [this]
  exact h u v
end PX

/-- The same error, or related results. -/
def ER (Φ : α → β → Uc.Fn × Aux → Prop) : Except Err α → Except Err β → Uc.Fn × Aux → Prop
  | .ok a, .ok b, t => Φ a b t
  | .error e, .error e', _ => e = e'
  | _, _, _ => False

variable (ef ob blank hard S X ver π ω) in
abbrev PP (I : Idx) (Φ : α → β → Uc.Fn × Aux → Prop) (c : Pt α) (c' : Pt β) (s : St2 ef ob blank X) : Prop :=
  PR ef ob blank hard S X ver π ω I (ER Φ) c.run c'.run s

namespace PP
variable {Φ Φ' : α → β → Uc.Fn × Aux → Prop} {c : Pt α} {c' : Pt β} {s : St2 ef ob blank X}
theorem mono (h : PP ef ob blank hard S X ver π ω I Φ c c' s) (e : ∀ a b t, Ext s.1.2.2 t → ¬ t.2.Bad → Φ a b t → Φ' a b t) : PP ef ob blank hard S X ver π ω I Φ' c c' s :=
  PX.mono h (by rintro (_ | _) (_ | _) t _ x y ⟨j, h⟩ <;> first | exact ⟨j, h⟩ | exact ⟨j, e _ _ _ x y h⟩)
theorem pure {a b} (h : Φ a b s.1.2.2) : PP ef ob blank hard S X ver π ω I Φ (Pure.pure a) (Pure.pure b) s := PX.pure ⟨rfl, h⟩
theorem throw (e) : PP ef ob blank hard S X ver π ω I Φ (throw e) (throw e) s := 
  PX.pure (Φ := fun a b t J => J = I ∧ ER Φ a b t) (a := .error e) (b := .error e) ⟨rfl, rfl⟩
theorem bindX {Ψ : Except Err γ → Except Err δ → Uc.Fn × Aux → Idx → Prop} {k : α → Pt γ} {k' : β → Pt δ}
    (h : PP ef ob blank hard S X ver π ω I Φ c c' s) (he : ∀ e t, Ψ (.error e) (.error e) t I)
    (hk : ∀ a b t, Ext s.1.2.2 t.1.2.2 → ¬ t.1.2.2.2.Bad → Φ a b t.1.2.2 → PX ef ob blank hard S X ver π ω I Ψ (k a).run (k' b).run t) :
    PX ef ob blank hard S X ver π ω I Ψ (c >>= k).run (c' >>= k').run s := by
  refine PX.bind h ?_
  rintro (_ | a) (_ | b) t _ x y ⟨rfl, z⟩
  · cases z; exact PX.pure (he _ _)
  · exact z.elim
  · exact z.elim
  · exact hk a b t x y z
theorem bind {Ψ : γ → δ → Uc.Fn × Aux → Prop} {k : α → Pt γ} {k' : β → Pt δ} (h : PP ef ob blank hard S X ver π ω I Φ c c' s)
    (hk : ∀ a b t, Ext s.1.2.2 t.1.2.2 → ¬ t.1.2.2.2.Bad → Φ a b t.1.2.2 → PP ef ob blank hard S X ver π ω I Ψ (k a) (k' b) t) :
    PP ef ob blank hard S X ver π ω I Ψ (c >>= k) (c' >>= k') s := h.bindX (fun _ _ => ⟨rfl, rfl⟩) hk
theorem map {Ψ : γ → δ → Uc.Fn × Aux → Prop} {k : α → γ} {k' : β → δ}
    (h : PP ef ob blank hard S X ver π ω I (fun a b t => Ψ (k a) (k' b) t) c c' s) : PP ef ob blank hard S X ver π ω I Ψ (k <$> c) (k' <$> c') s := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ _ _ _ _ e => pure e
theorem call {q : Pw.Call ℕ St' ℕ} {Φ : q.Ans → q.Ans → Uc.Fn × Aux → Prop} (h : PR ef ob blank hard S X ver π ω I Φ (aq q) (aq q) s) :
    PP ef ob blank hard S X ver π ω I Φ (call q) (call q) s := PX.map h
theorem need {o : Option γ} {e} {k : γ → Pt α} {k' : γ → Pt β} (h : ∀ a, o = some a → PP ef ob blank hard S X ver π ω I Φ (k a) (k' a) s) :
    PP ef ob blank hard S X ver π ω I Φ (need e o >>= k) (need e o >>= k') s := by
  cases o; exacts [throw _, h _ rfl]
theorem check {p : Bool} {e} {k : Unit → Pt α} {k' : Unit → Pt β} (h : p → PP ef ob blank hard S X ver π ω I Φ (k ()) (k' ()) s) :
    PP ef ob blank hard S X ver π ω I Φ (check e p >>= k) (check e p >>= k') s := by
  cases p; exacts [throw _, h rfl]
theorem lift {o : Except Err γ} {k : γ → Pt α} {k' : γ → Pt β} (h : ∀ a, o = .ok a → PP ef ob blank hard S X ver π ω I Φ (k a) (k' a) s) :
    PP ef ob blank hard S X ver π ω I Φ (lift o >>= k) (lift o >>= k') s := by
  cases o; exacts [throw _, h _ rfl]
theorem hash {n l fs} {k : Bytes → Pt α} {k' : Bytes → Pt β}
    (h : ∀ t : St2 ef ob blank X, Ext s.1.2.2 t.1.2.2 →
      PP ef ob blank hard S X ver π ω I Φ (k (hashF (fH ω) n l fs)) (k' (hashF (fH ω) n l fs)) t) :
    PP ef ob blank hard S X ver π ω I Φ (hash n l fs >>= k) (hash n l fs >>= k') s :=
  PX.left (Det.hash _ _ _) fun t e _ => PX.right (Det.hash _ _ _) (h t e)
theorem rand {n} {k : Bytes → Pt α} {k' : Bytes → Pt β}
    (h : ∀ (a : Bytes) (t : St2 ef ob blank X), Ext s.1.2.2 t.1.2.2 → a.length = n → PP ef ob blank hard S X ver π ω I Φ (k a) (k' a) t) :
    PP ef ob blank hard S X ver π ω I Φ (rand n >>= k) (rand n >>= k') s :=
  (call (ask_same I (.rand n) (by simp) s)).bind (by rintro a _ t e - ⟨rfl, l⟩; exact h a t e l)
end PP

/-! ### First steps -/

/-- The sessions run under this reference and tag on this input, with these requests. -/
def Runs (f : Uc.Fn) (ref tag x : Bytes) (len : ℕ) (ps : List (Pending St')) (reqs : List Bytes) : Prop :=
  List.Forall₂ (fun p q => ∃ j, p = (.inl j, len) ∧ Ses f j ref tag x q) ps reqs
theorem Runs.ext {a b : Uc.Fn × Aux} (e : Ext a b) {r t x n ps qs} (h : Runs a.1 r t x n ps qs) : Runs b.1 r t x n ps qs :=
  h.imp fun _ _ ⟨j, k, l⟩ => ⟨j, k, e.ses _ _ _ _ _ l⟩

theorem asks_same {kref k tag x} (n : ℕ) (s : St2 ef ob blank X) (hk : s.1.2.2.1.held[k]? = some (some kref)) :
    PP ef ob blank hard S X ver π ω I (fun a b t => a = b ∧ ∃ reqs : List Bytes, reqs.length = n ∧ (∀ q ∈ reqs, q.length < 2 ^ 32) ∧
        a.map Prod.fst = reqs.map put32 ∧ (n ≠ 0 → shape kref ≠ none) ∧
        ∀ sh, shape kref = some sh → Runs t.1 kref tag x sh.resp (a.map Prod.snd) reqs)
      ((List.replicate n ()).mapM fun _ => ask shape (kref, k) tag x)
      ((List.replicate n ()).mapM fun _ => ask shape (kref, k) tag x) s := by
  induction n generalizing s with
  | zero => exact .pure ⟨rfl, [], rfl, nofun, rfl, fun e => absurd rfl e, fun _ _ => .nil⟩
  | succ n ih =>
    rw [List.replicate_succ, List.mapM_cons]
    refine PP.bind (Φ := fun a b t => a = b ∧ ∃ q j sh, shape kref = some sh ∧ q.length < 2 ^ 32 ∧
      a = (put32 q, .inl j, sh.resp) ∧ Ses t.1 j kref tag x q) ?_ ?_
    · refine .need fun sh es => (PP.call (blind_same I k tag x s hk)).bind ?_
      rintro o _ t - - ⟨rfl, h⟩
      refine .need fun r e => .check fun l => .pure ⟨rfl, ?_⟩
      obtain ⟨j, a, b⟩ := h r e
      exact ⟨r.1, j, sh, es, by simpa using l, by rw [← a], b⟩
    · rintro _ _ t e - ⟨rfl, q, j, sh, es, l, rfl, h⟩
      refine (ih t (e.holds hk)).bind ?_
      rintro as _ u e' - ⟨rfl, reqs, rfl, a₁, a₂, -, a₃⟩
      refine .pure ⟨rfl, q :: reqs, rfl, List.forall_mem_cons.2 ⟨l, a₁⟩, by simp [a₂], fun _ => by simp [es], fun sh' es' => ?_⟩
      cases es.symm.trans es'
      exact .cons ⟨j, rfl, e'.ses _ _ _ _ _ h⟩ (a₃ _ es)

/-- A call that waits for its reply. -/
structure Ready (shape : Bytes → Option Shape) (tenant msg : Bytes) (f : Uc.Fn) (p : Waiting St') : Prop where
  tag : tag "harden" tenant p.record.handle = .ok p.tag
  kref : p.record.kref.length < 256
  handle : p.record.handle.length = 32
  ok : p.record.stretch.ok
  env : p.record.envelope.length = num(64 + digestBytes)
  runs : ∃ sh reqs, shape p.record.kref = some sh ∧ readMsg.all msg = .ok (p.record.handle, p.record.kref, reqs) ∧
    Runs f p.record.kref p.tag p.x sh.resp p.states reqs
theorem Ready.ext {a b tenant m p} (e : Ext a b) (h : Ready shape tenant m a.1 p) : Ready shape tenant m b.1 p :=
  ⟨h.tag, h.kref, h.handle, h.ok, h.env, let ⟨sh, qs, x, y, z⟩ := h.runs; ⟨sh, qs, x, y, z.ext e⟩⟩

def withEnv (p : Waiting St') (e : Bytes) : Waiting St' := { p with record := { p.record with envelope := e } }
def Holds (f : Uc.Fn) (w : Web ℕ) : Prop := ∀ k ∈ w.key :: w.older, f.held[k.2]? = some (some k.1)

theorem start_pair {w : Web ℕ} {a x r n} (hn : n = 1 ∨ n = 2) (e) (s : St2 ef ob blank X) (hw : Holds s.1.2.2.1 w)
    (h₁ : r.handle.length = 32) (h₂ : r.stretch.ok) (h₃ : r.envelope.length = num(64 + digestBytes)) :
    PP ef ob blank hard S X ver π ω I (fun o o' t => o' = (o.1, withEnv o.2 e) ∧ o.2.account = a ∧ o.2.record = r ∧ o.2.x = x ∧
        Ready shape w.tenant o.1 t.1 o.2)
      (start shape w a x r n) (start shape w a x { r with envelope := e } n) s := by
  refine .need fun k hk => .lift fun t ht => .lift fun kr hr => (asks_same _ s ?_).bind ?_
  · exact hw (r.kref, k) (by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 hk; rw [e]; simp)
  · rintro as _ u x' - ⟨rfl, reqs, l, lt, e, hs, h⟩
    obtain ⟨sh, es⟩ := Option.ne_none_iff_exists'.1 (hs (by omega))
    refine .pure ⟨rfl, rfl, rfl, rfl, ht, (put8_eq_ok.1 hr).1, h₁, h₂, h₃, sh, reqs, es, ?_, h sh es⟩
    rw [Parser.all_eq_ok, readMsg, List.append_assoc, Parser.bind_of_ok (take_append h₁ _),
      Parser.bind_of_ok (field8_eq_ok.2 ⟨kr, hr, rfl⟩),
      Parser.bind_of_ok (requests_eq_ok.2 ⟨lt, by rw [e, List.append_nil], by rw [l]; exact hn.imp (⟨·, rfl⟩) id⟩)]
    rfl

theorem verify_pair {w : Web ℕ} {a pw r r'} (s : St2 ef ob blank X) (hw : Holds s.1.2.2.1 w) (ok : w.stretch.ok) (e : Option Bytes)
    (hr : r = r' ∧ e = none ∨ ∃ b b' q v, r = some b ∧ r' = some b' ∧ e = some v ∧ Record.read.all b = .ok q ∧
      Record.read.all b' = .ok { q with envelope := v }) :
    PP ef ob blank hard S X ver π ω I (fun o o' u => o' = (o.1, withEnv o.2.1 (e.getD o.2.1.record.envelope), o.2.2) ∧ o.2.1.account = a ∧
        (∀ b ∈ r, Record.read.all b = .ok o.2.1.record) ∧ (r = none → o.2.1.record.envelope = List.replicate num(64 + digestBytes) 0) ∧
        o.2.1.x = hashF (fH ω) num(digestBytes) "input" [pw] ∧ Ready shape w.tenant o.1 u.1 o.2.1)
      (verify shape w a pw r) (verify shape w a pw r') s := by
  have go : ∀ (t : St2 ef ob blank X) (q : Record) v, Ext s.1.2.2 t.1.2.2 → e.getD q.envelope = v → q.handle.length = 32 →
      q.stretch.ok → q.envelope.length = num(64 + digestBytes) → (∀ b ∈ r, Record.read.all b = .ok q) →
      (r = none → q.envelope = List.replicate num(64 + digestBytes) 0) →
      PP ef ob blank hard S X ver π ω I (fun o o' u => o' = (o.1, withEnv o.2.1 (e.getD o.2.1.record.envelope), o.2.2) ∧ o.2.1.account = a ∧
        (∀ b ∈ r, Record.read.all b = .ok o.2.1.record) ∧ (r = none → o.2.1.record.envelope = List.replicate num(64 + digestBytes) 0) ∧
        o.2.1.x = hashF (fH ω) num(digestBytes) "input" [pw] ∧ Ready shape w.tenant o.1 u.1 o.2.1)
      (do let (m, p) ← start shape w a (← input pw) q 1; Pure.pure (m, p, decide (q.kref ≠ w.key.1 ∨ q.stretch ≠ w.stretch)))
      (do let (m, p) ← start shape w a (← input pw) { q with envelope := v } 1
          Pure.pure (m, p, decide (q.kref ≠ w.key.1 ∨ q.stretch ≠ w.stretch))) t := fun t q v x hv a₁ a₂ a₃ a₄ a₅ => by
    refine .hash fun t' x' => (start_pair (.inl rfl) v t' (fun k m => (x.trans x').holds (hw k m)) a₁ a₂ a₃).bind ?_
    rintro ⟨m, p⟩ _ u - - ⟨rfl, b₁, rfl, b₂, b₃⟩
    exact .pure ⟨by rw [hv], b₁, a₄, a₅, b₂, b₃⟩
  refine .hash fun t x => ?_
  rcases hr with ⟨rfl, rfl⟩ | ⟨b, b', q, v, rfl, rfl, rfl, hq, hq'⟩
  · cases r with
    | none => exact go t _ _ x rfl (length_hashF _ (by decide) ..) ok (by simp [Web.blank]) nofun fun _ => rfl
    | some b =>
      exact .lift fun q hq => go t q _ x rfl (read_ok hq).1 (read_ok hq).2.1 (read_ok hq).2.2 (by rintro _ ⟨⟩; exact hq) nofun
  · simp only [Option.elim, hq, hq']
    exact go t q v x rfl (read_ok hq).1 (read_ok hq).2.1 (read_ok hq).2.2 (by rintro _ ⟨⟩; exact hq) nofun

/-! ### Responses -/

theorem code_inj : Function.Injective code := fun a b e => by
  have := Encodable.encode_injective (by simpa [code] using congrArg List.length e)
  have m : Function.Injective (List.map (BitVec.toNat (w := 8))) := List.map_injective_iff.2 fun _ _ => BitVec.eq_of_toNat_eq
  cases a <;> cases b <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at this
  · rw [this]
  · rw [m this.1, Option.map_injective m this.2]

variable (ob ω) in
/-- A value that is in the log, and the name of its function. -/
def Val (a : Aux) (tag x : Bytes) (P : Index → Prop) (y y' : Bytes) : Prop :=
  ∃ ι, y = ob (fP ω (ι, tag, x)) ∧ y' = code ι ∧ ((ι, tag, x), y) ∈ a.plog ∧ P ι
omit [Fintype O] [Nonempty O] in
theorem Val.iff {a : Aux} (c : ¬ a.Clash) {tag x P y y' z z'} (h : Val ob ω a tag x P y y') (k : Val ob ω a tag x P z z') :
    y = z ↔ y' = z' := by
  obtain ⟨ι, rfl, rfl, m, -⟩ := h
  obtain ⟨ι', rfl, rfl, m', -⟩ := k
  refine ⟨fun e => by_contra fun n => c (.inr (.inl ⟨_, m, _, m', fun x => n ?_, e⟩)), fun e => by rw [code_inj e]⟩
  cases x; rfl

/-- The string starts with the responses of key `i` to the requests. -/
def Served (f : Uc.Fn) (i : ℕ) (tag : Bytes) (len : ℕ) : List Bytes → Bytes → Prop
  | [], _ => True
  | q :: qs, b => ((i, tag, q), b.take len) ∈ f.answers ∧ Served f i tag len qs (b.drop len)
theorem Served.ext {a b : Uc.Fn × Aux} (e : Ext a b) {i t n qs r} (h : Served a.1 i t n qs r) : Served b.1 i t n qs r := by
  induction qs generalizing r with
  | nil => trivial
  | cons _ _ ih => exact ⟨e.answers h.1, ih h.2⟩
theorem served_of {f : Uc.Fn} {i t n qs rs} (h : List.Forall₂ (fun q r => r.length = n ∧ ((i, t, q), r) ∈ f.answers) qs rs) :
    Served f i t n qs rs.flatten := by
  induction h with
  | nil => trivial
  | cons h _ ih => exact ⟨by rw [List.flatten_cons, List.take_left' h.1]; exact h.2,
      by rw [List.flatten_cons, List.drop_left' h.1]; exact ih⟩

theorem finalize_list {ref tag x len} (o : Option ℕ) (ps qs b) (s : St2 ef ob blank X) (h : Runs s.1.2.2.1 ref tag x len ps qs)
    (hs : ∀ i ∈ o, s.1.2.2.1.owner ref = some i ∧ (ver ∨ Served s.1.2.2.1 i tag len qs b)) :
    PP ef ob blank hard S X ver π ω I (fun r r' t => r.2 = r'.2 ∧ List.Forall₂ (Val ob ω t.2 tag x fun ι => ∀ i ∈ o, ι = .own i) r.1 r'.1)
      (finalize ps b) (finalize ps b) s := by
  induction ps generalizing b s qs with
  | nil => exact .pure ⟨rfl, .nil⟩
  | cons p ps ih =>
    obtain _ | ⟨⟨j, rfl, hj⟩, h⟩ := h
    refine .check fun _ => (PP.call (finalize_pair I _ s hj)).bind ?_
    rintro _ _ t e - (⟨rfl, rfl⟩ | ⟨ι, rfl, rfl, m, k⟩)
    · exact .throw _
    refine (ih _ _ t (Runs.ext e h) fun i m => ⟨e.owner (hs i m).1, (hs i m).2.imp_right (·.2.ext e)⟩).bind ?_
    rintro ⟨ys, r⟩ ⟨_, _⟩ u e' - ⟨rfl, k'⟩
    exact .pure ⟨rfl, .cons ⟨ι, rfl, rfl, e'.plog m, fun i m => k i (hs i m).1 ((hs i m).2.imp_right (·.1))⟩ k'⟩

theorem agree_pair {ref tag x len} (o : Option ℕ) (ps qs b) (s : St2 ef ob blank X) (h : Runs s.1.2.2.1 ref tag x len ps qs)
    (hs : ∀ i ∈ o, s.1.2.2.1.owner ref = some i ∧ (ver ∨ Served s.1.2.2.1 i tag len qs b)) :
    PP ef ob blank hard S X ver π ω I (fun y y' t => Val ob ω t.2 tag x (fun ι => ∀ i ∈ o, ι = .own i) y y') (agree ps b) (agree ps b) s := by
  refine (finalize_list o ps qs b s h hs).bind ?_
  rintro ⟨ys, r⟩ ⟨ys', _⟩ t - g ⟨rfl, k⟩
  dsimp only at k ⊢
  obtain _ | @⟨y, y', ys, ys', v, k⟩ := k
  · exact .throw _
  have : (r = [] ∧ ∀ z ∈ y :: ys, z = y) ↔ (r = [] ∧ ∀ z ∈ y' :: ys', z = y') := by
    refine and_congr_right fun _ => ?_
    simp only [List.forall_mem_cons, true_and]
    clear h hs
    induction k with
    | nil => simp
    | cons a _ ih => simp only [List.forall_mem_cons, ih, a.iff (fun c => g (.inl c)) v]
  change PP ef ob blank hard S X ver π ω I _ (check _ _ >>= _) (check _ _ >>= _) t
  rw [decide_eq_decide.2 this]
  exact .check fun _ => .pure v

end Sylvanite.Pw.Raid.Sync
