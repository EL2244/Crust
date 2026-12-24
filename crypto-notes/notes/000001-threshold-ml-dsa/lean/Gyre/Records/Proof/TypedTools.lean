import Gyre.Records.Proof.TypedMono
/-! # Meanings of new digests, and the common parts of moves -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem hash_logged (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (x : Node p π) (nb : ¬ (r.next z.public mat Γ H E g (.hash x)).2.bad) :
    Logged (r.next z.public mat Γ H E g (.hash x)) x (g.2 (.hash x)) := logged F.keeps h x nb
/-- A logged node means what it means in the present record. -/
theorem Logged.get (h : Good z.public mat Γ H E g r) {x e} (l : Logged r x e) : ∃ k γ, r.1.get e = (r.1.sized k).meaning z.public mat Γ H E γ (.hash x) := by
  obtain ⟨k, hk⟩ := l; exact ⟨k, means_now h hk⟩
theorem Logged.ne (h : Good z.public mat Γ H E g r) {x e} (l : Logged r x e) : e ≠ 0 := by obtain ⟨k, hk⟩ := l; exact (h.wf.lt _ _ _ hk).2.2.1
section Gets
variable (h : Good z.public mat Γ H E g r) {e : Digest}
include h
theorem get_body {v} (l : Logged r (.body v) e) : r.1.get e = some (.body v) := by obtain ⟨_, _, q⟩ := l.get h; exact q
theorem get_parcel {v} (l : Logged r (.parcel v) e) : r.1.get e = some (.parcel v) := by obtain ⟨_, _, q⟩ := l.get h; exact q
theorem get_matrix {v} (l : Logged r (.matrix v) e) : r.1.get e = some (.matrix v) := by obtain ⟨_, _, q⟩ := l.get h; exact q
theorem get_key {a v} (l : Logged r (.key a v) e) : r.1.get e = some (.key a v) := by obtain ⟨_, _, q⟩ := l.get h; exact q
theorem get_next {V a W v} (hV : r.1.script V = some (a, W)) (l : Logged r (.next V v) e) : r.1.script e = some (a, W.push v) := by
  obtain ⟨k, _, q⟩ := l.get h
  rw [script_get, q]
  show Option.map _ (Core.script _ V) = _
  rw [show (Core.sized _ k).script V = _ from hV]; rfl
theorem get_group {V a W G} (hV : r.1.script V = some (a, W)) (ok : a.1.com.Ok) (hG : G ⊆ a.1.com.members)
    (l : Logged r (.group V (numbers a.1.com G)) e) : r.1.get e = some (.group a W G) := by
  obtain ⟨k, _, q⟩ := l.get h
  have h₁ : (Core.sized _ k).script V = _ := hV
  rw [q]; simp [Core.meaning, h₁, setOf_numbers ok hG]
theorem get_gift {v} (l : Logged r (.gift v) e) : r.1.gift e = some v := by obtain ⟨_, _, q⟩ := l.get h; exact gift_get.2 q
/-- Each logged purpose has a meaning, with its committee. -/
theorem get_purpose {n o a f T ids} (l : Logged r (.purpose n o a f T ids) e) :
    ∃ m, r.1.purpose e = some ((r.1.sized m).aim (mark n ids) o a (seats z.public f T ids)) := by
  obtain ⟨m, _, q⟩ := l.get h; exact ⟨m, purpose_get.2 q⟩
/-- A record of the right form means itself. -/
theorem get_record {u u₀} {k : Sheet π} (hu : r.1.purpose u = some u₀) (hc : u₀.2.2 = (k.seated z.public).com) (ok : (k.seated z.public).com.Ok)
    (hk : (everyone (k.seated z.public).com).map (k.seated z.public).keys = k.links) (l : Logged r (.record u k.links) e) :
    r.1.record e = some (u₀, ⟨u₀.2.1, u₀.2.2, (k.seated z.public).keys⟩) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).purpose u = _ := hu
  rw [record_get, q]
  simp only [Core.meaning, h₁, Option.bind_eq_bind, Option.bind_some, hc]
  exact if_pos ⟨hk, ok⟩
/-- A logged record means a record or a stray, with the purpose that it names. -/
theorem get_either {u u₀ links} (hu : r.1.purpose u = some u₀) (l : Logged r (.record u links) e) :
    (∃ R, r.1.record e = some (u₀, R)) ∨ r.1.get e = some (.stray u₀ links) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).purpose u = _ := hu
  simp only [Core.meaning, h₁, Option.bind_eq_bind, Option.bind_some] at q
  split_ifs at q
  exacts [.inl ⟨_, record_get.2 q⟩, .inr q]
/-- The name of a new key. -/
theorem get_name {sid V a W k rho u R n} (hb : r.1.batch sid = some a) (ha : a.1 = .keygen R n) (hV : r.1.script V = some (a, W))
    (hk : r.1.get k = some (.key rho u)) (l : Logged r (.name sid V k) e) : r.1.label e = some (.born R n a.2 W rho u) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).batch sid = _ := hb
  have h₂ : (Core.sized _ n).within a V = _ := within_eq hV
  have h₃ : (Core.sized _ n).get k = _ := hk
  rw [Core.label, q]
  simp [Core.meaning, h₁, h₂, h₃, ha]
/-- The name of a key that has moved. -/
theorem get_moved {sid V a W k old R n} (hb : r.1.batch sid = some a) (ha : a.1 = .reshare old R n) (hV : r.1.script V = some (a, W))
    (hk : r.1.get k = some (.key old.bare.key.1 old.bare.key.2)) (l : Logged r (.name sid V k) e) :
    r.1.label e = some (.moved old R n a.2 W) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).batch sid = _ := hb
  have h₂ : (Core.sized _ n).within a V = _ := within_eq hV
  have h₃ : (Core.sized _ n).get k = _ := hk
  rw [Core.label, q]
  simp [Core.meaning, h₁, h₂, h₃, ha]
theorem get_vote {sid a} (hb : r.1.batch sid = some a) (l : Logged r (.statement 7 sid 0 0) e) : r.1.get e = some (.claim a .vote) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).batch sid = _ := hb
  rw [q]; simp [Core.meaning, h₁]
theorem get_vouch {sid V a W} (hb : r.1.batch sid = some a) (hV : r.1.script V = some (a, W))
    (l : Logged r (.statement (if (shape Γ H E a W).1 then 3 else 1) sid V 0) e) : r.1.get e = some (.claim a (.vouch W)) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).batch sid = _ := hb
  have h₂ : (Core.sized _ n).within a V = _ := within_eq hV
  have h₃ : (if (shape Γ H E a W).1 then 3 else 1) ≠ 7 := by split_ifs <;> omega
  rw [q]; simp [Core.meaning, h₁, h₂, h₃]
theorem get_shares {sid V a W y v} (hb : r.1.batch sid = some a) (hV : r.1.script V = some (a, W)) (ly : Logged r (.body v) y)
    (l : Logged r (.statement (if (shape Γ H E a W).1 then 3 + (shape Γ H E a W).2 else 2) sid V y) e) :
    r.1.get e = some (.claim a (.shares W v)) := by
  obtain ⟨n, _, q⟩ := l.get h
  have h₁ : (Core.sized _ n).batch sid = _ := hb
  have h₂ : (Core.sized _ n).within a V = _ := within_eq hV
  have h₃ : (Core.sized r.1 n).body y = some v := by
    show (r.1.get y).bind _ = _
    rw [get_body h ly]; rfl
  rw [q]; simp [Core.meaning, h₁, h₂, h₃, ly.ne h]
end Gets
theorem aim_com (c : Core p π) (n o a k) : (c.aim n o a k).2.2 = k := by
  unfold Core.aim; split_ifs
  · rfl
  · split
    · split_ifs <;> rfl
    all_goals rfl
theorem calm_vouching {o} (l sid V) : Calm o (vouching (p := p) (π := π) l sid V) := calm_hash _
theorem calm_sharing {o} (l k sid V v) : Calm o (sharing (p := p) (π := π) l k sid V v) := (calm_hash _).bind fun _ => calm_hash _
theorem ev_vouching (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) {sid V a W l k} (hb : r.1.batch sid = some a)
    (hV : r.1.script V = some (a, W)) (hs : shape Γ H E a W = (l, k)) (nb : ¬ (ev mat Γ H E g z b (vouching l sid V) r).2.2.bad) :
    (ev mat Γ H E g z b (vouching l sid V) r).2.1.get (ev mat Γ H E g z b (vouching l sid V) r).1 = some (.claim a (.vouch W)) := by
  obtain ⟨L, q⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (vouching l sid V) (r := r)
  exact get_vouch (q h nb) (L.grows.batch hb) (L.grows.script hV) (by rw [hs]; exact hash_logged F h _ nb)
theorem ev_sharing (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) {sid V a W l k} (hb : r.1.batch sid = some a)
    (hV : r.1.script V = some (a, W)) (hs : shape Γ H E a W = (l, k)) (v) (nb : ¬ (ev mat Γ H E g z b (sharing l k sid V v) r).2.2.bad) :
    (ev mat Γ H E g z b (sharing l k sid V v) r).2.1.get (ev mat Γ H E g z b (sharing l k sid V v) r).1 = some (.claim a (.shares W v)) := by
  obtain ⟨L, q⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (sharing l k sid V v) (r := r)
  have L₂ := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps (r.next z.public mat Γ H E g (.hash (.body v)))
    (.hash (.statement (if l then 3 + k else 2) sid V (g.2 (.hash (.body v)))))
  have n₁ := fun b => nb (L₂.bad b)
  exact get_shares (q h nb) (L.grows.batch hb) (L.grows.script hV) ((hash_logged F h _ n₁).mono L₂)
    (by rw [hs]; exact hash_logged F (next_good F.keeps h _ n₁) _ nb)
theorem law2_hash (F : Fine Γ z z' enc enc₀) {c₀ ap r₀} (B : Books g z enc enc₀ c₀ ap r₀ b d.book b₀) (e : d.core = r.1) (x w) :
    law2 Γ H E g z enc₀ (own z' mat Γ H E (hash x)) d w = .pure ((g.2 (.hash x), { d with core := (r.next z.public mat Γ H E g (.hash x)).1 }), w) :=
  law2_own F (calm_hash x) B e w
theorem Rel.hash (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (x : Node p π) (nb : ¬ (r.next z.public mat Γ H E g (.hash x)).2.bad) :
    Rel mat Γ H E g z enc enc₀ s (b, r.next z.public mat Γ H E g (.hash x)) { d with core := (r.next z.public mat Γ H E g (.hash x)).1 } t b₀ := h.ev F (calm_hash (o := false) x) nb
theorem own_bind (c : Code p π α) (f : α → Code p π β) : own z' mat Γ H E (c >>= f) = own z' mat Γ H E c >>= fun a => own z' mat Γ H E (f a) :=
  funext fun _ => Prog.serve_bind _ _ _ _
/-- Once the record is bad, nothing more is asked. -/
theorem bad_alike (F : Fine Γ z z' enc enc₀) (nb : r.2.bad) (c : Code p π (α × State p π)) (q) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z c (b, r)) q := by
  intro φ φ' _ hφ
  have := lawWith_inv (h := host1 mat Γ H E g z) (Inv := fun u => u.2.2.bad) (fun x u hu a ha => by
    rcases x with x | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha; exact hu
    · rw [host1, PMF.mem_support_pure_iff] at ha; subst ha; exact (next_later F.keeps _ _).bad hu) c (s := (b, r)) nb
  rw [one_mul, add_zero, ← mean_const q (mean _ φ)]
  exact mean_mono _ fun a' _ => mean_le _ fun a ha => hφ a a' (.inl (this a ha))
theorem alike_pure {o o' : α} {s' r' d' t' b' b₀'} (h : ¬ r'.2.bad → o = o' ∧ Rel mat Γ H E g z enc enc₀ s' (b', r') d' t' b₀') :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (PMF.pure ((o, s'), b', r')) (PMF.pure ((o', d'), t', b₀')) :=
  Coupled.pure (by by_cases nb : r'.2.bad; exacts [.inl nb, .inr (h nb)])
/-- Both sides run the same public code, and go on from related states. -/
theorem public_bind (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {c : Code p π β} (hc : Calm false c)
    {f : β → Code p π (α × State p π)} {f' : β → Ex p π α}
    (next : ∀ a r' d', ev mat Γ H E g z b c r = (a, r') → ¬ r'.2.bad → Later r r' → Rel mat Γ H E g z enc enc₀ s (b, r') d' t b₀ → d'.faces = d.faces →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f a) (b, r')) (law2 Γ H E g z enc₀ (f' a) d' (t, b₀))) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (c >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E c >>= f') d (t, b₀)) := by
  rw [law1, lawWith_seq, ← law1, law1_calm hc, PMF.pure_bind, law2_bind, law2_own F hc h.books h.core, PMF.pure_bind]
  by_cases nb : (ev mat Γ H E g z b c r).2.2.bad
  · exact bad_alike F nb _ _
  · exact next _ _ _ rfl nb (ev_good b F.keeps c).1 (h.ev F hc nb) rfl
theorem law1_step {o} {c : Code p π β} (hc : Calm o c) (f : β → Code p π α) :
    law1 mat Γ H E g z (c >>= f) (b, r) = law1 mat Γ H E g z (f (ev mat Γ H E g z b c r).1) (b, (ev mat Γ H E g z b c r).2) := by
  rw [law1, lawWith_seq, ← law1, law1_calm hc, PMF.pure_bind]
theorem law1_go (k : Digest → α) (w : Node p π) : law1 mat Γ H E g z (k <$> hash w) (b, r) = .pure (k (g.2 (.hash w)), b, r.next z.public mat Γ H E g (.hash w)) :=
  law1_calm (o := false) (.map _ (calm_hash w)) b r

/-- The moves of a process that has joined a batch. -/
def inBatch : Move p π → Prop
  | .test .. | .answer .. | .parts .. | .sums .. | .coin _ | .vouch _ | .pass .. | .release _ | .take .. | .message .. | .vote _
  | .disclose .. | .attest .. => True
  | _ => False
abbrev status (t : Records.State p π.bare) (y : Records.Proc p π.bare) : Records.Sent p π.bare :=
  { script := y.script, halted := y.halted, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) }
variable (g z) in
/-- What is known of a process in a batch. -/
structure Here (r : Rec p π) (s : State p π) (d : Desk p π) (t : Records.State p π.bare) (n : ℕ) (x : Proc p π)
    (y : Records.Proc p π.bare) (f : Face p π) (B M₀ sp) : Prop where
  hx : s.procs[n]? = some x
  hy : t.procs[n]? = some y
  hf : d.faces[n]? = some f
  twins : Twins g z s.seeds s.approved r n x y f
  share : shareOf t y = some x.s1
  batch : x.batch = some B
  joined : Joined g s.approved r.1 x y f B (y.job, M₀)
  members : y.members = some (M₀, sp) ∧ ∀ i, ∀ m ∈ B.M i, sp i = m.2
theorem Here.mono {n x y f B M₀ sp d'} (A : Here g z r s d t n x y f B M₀ sp) (L : Later r r') (e : d'.faces = d.faces) :
    Here g z r' s d' t n x y f B M₀ sp := ⟨A.hx, A.hy, e ▸ A.hf, A.twins.mono L, A.share, A.batch, A.joined.mono L.grows, A.members⟩
theorem enter (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {mv : Move p π} (hm : inBatch mv)
    (step : ∀ x y f B M₀ sp, Here g z r s d t mv.proc x y f B M₀ sp →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (step enc mat Γ H E mv.proc x B mv s) (b, r))
        (law2 Γ H E g z enc₀ (act z' enc mat Γ H E mv.proc f B (status t y) mv) d (t, b₀))) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (drive enc mat Γ H E z.public mv s) (b, r)) (law2 Γ H E g z enc₀ (mimic z' enc mat Γ H E mv) d (t, b₀)) := by
  have stay : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (pure (({} : Sent p π), s)) (b, r)) (law2 Γ H E g z enc₀ (pure {}) d (t, b₀)) :=
    Coupled.pure (.inr ⟨rfl, h⟩)
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[mv.proc]? with _ | x
  · have hf : d.faces[mv.proc]? = none := by simpa [h.length.2] using hx
    cases mv <;> first | exact hm.elim | (simp only [drive, hx, hf]; exact stay)
  · obtain ⟨y, f, hy, hf, T, q⟩ := h.procs _ _ hx
    have go : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (x.batch.elim (pure ({}, s)) fun a => Typed.step enc mat Γ H E mv.proc x a mv s) (b, r))
        (law2 Γ H E g z enc₀ (f.batch.elim (pure {}) fun a => do act z' enc mat Γ H E mv.proc f a (← move (.status mv.proc)) mv) d (t, b₀)) := by
      rw [T.face.2.2.2.1]
      rcases hb : x.batch with _ | B
      · exact stay
      · obtain ⟨⟨j, M₀⟩, J⟩ := T.joined _ hb
        obtain rfl : j = y.job := J.job
        obtain ⟨sp, hs⟩ := J.members
        simp only [Option.elim_some]
        rw [law2_bind, law2_status hy, PMF.pure_bind]
        exact step x y f B M₀ sp ⟨hx, hy, hf, T, q, hb, J, hs⟩
    cases mv <;> first | exact hm.elim | (simp only [drive, hx, hf]; exact go)
end Gyre.Records.Typed
