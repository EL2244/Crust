import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.WorksDefs
import Sylvanite.Proof.Math.Passwords.LinHarden
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
import Sylvanite.Proof.Math.Passwords.Login.LiveSuites
/-! The hardening story is linear, cheap, and ends well if the OPRF works. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Login
variable {K St SK K' St' SK' S : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant account : Bytes)

section
variable {a : Price}
theorem answer_cost (keys t m) : SpP a (fun _ => True) (answer shape rates tenant keys t m : Party K St SK _)
    (a.block * 4 + a.eval * 2) := (serve_cost ..).bind fun _ _ => (SpP.need ..).mono fun _ _ => trivial
theorem setUp_cost (keys t) {c : Party K St SK _} {n}
    (h : SpP a (fun o => o.2.1.states.length ≤ 2 ∧ o.2.2.length ≤ 32) c n) : SpP a (fun _ => True)
      (setUp shape rates tenant keys t c) (n + (a.block * 8 + a.eval * 2 + a.fin * 2 + a.hard + a.rand)) :=
  h.bind fun _ h => (answer_cost ..).bind fun _ _ => (enrolled_cost 2 _ h.1 h.2).bind fun _ _ => .pure' trivial
theorem test_cost' (keys w t pw r) : SpP a (·.secret.length ≤ 32)
    (test shape rates tenant account keys w t pw r : Party K St SK _)
      (a.block * 10 + a.hard + a.start + a.eval * 2 + a.fin) :=
  (verify_cost ..).bind fun _ h => (answer_cost ..).bind fun _ _ => (verified_cost 1 _ _ h).mono fun _ h => h
theorem first_cost (w : Web K) (pw) : SpP a (fun o => o.2.1.states.length ≤ 2 ∧ o.2.2.length ≤ 32)
    (enrol shape w account pw none : Party K St SK _) (a.rand * 2 + a.block + a.start * 2) :=
  (SpP.rand _).bind fun _ e => (SpP.rand _).bind fun _ _ => (SpP.enrolment ..).zb fun _ h =>
    (SpP.input _).bind fun _ _ => (start_cost shape 2 _ _ _ _ h).bind fun _ h => .pure' ⟨h, e.le⟩

theorem story_cost (t decoy pw pw') (old new : Both K SK) : SpP a (fun _ => True)
    (story shape rates tenant account t decoy pw pw' old new : Party K St SK _)
    (a.block * 530 + a.rand * 50 + a.start * 10 + a.eval * 14 + a.fin * 12 + a.hard * 10) :=
  (setUp_cost _ _ _ _ _ (first_cost ..)).bind fun _ _ => (test_cost' ..).bind fun _ _ => (test_cost' ..).bind fun _ h =>
  (setUp_cost _ _ _ _ _ ((rekey_cost ..).mono (fun _ e => ⟨e.1, e.2 ▸ h⟩) le_rfl)).bind fun _ _ => (test_cost' ..).bind fun _ h =>
  (setUp_cost _ _ _ _ _ ((enrol_cost ..).mono (fun _ e => ⟨e.1, e.2 ▸ h⟩) le_rfl)).bind fun _ _ =>
  (test_cost' ..).bind fun _ _ => .pure' trivial
end

/-! ### The story ends well -/
section
variable {rates tenant account} {W : Run K St SK} {b : Both K SK} {sh : Shape}

/-- The key is known to the run, to the web server and to the service. -/
structure Held (W : Run K St SK) (b : Both K SK) (sh : Shape) (w : Web K) (keys : List (Key SK)) : Prop where
  mem : b ∈ W.keys
  shape : W.shape b.kref = some sh
  short : b.kref.length < 256
  tenant : w.tenant.length < 256
  web : (w.key :: w.older).lookup b.kref = some b.pk
  service : keys.lookup b.kref = some b.sk

variable {w : Web K} {keys : List (Key SK)} (h : Held W b sh w keys)
include h

theorem asking_ok {t x : Bytes} (ht : t.length < 1024) (hx : x.length = num(digestBytes)) : W.Ok (ask W.shape (b.kref, b.pk) t x) fun o =>
    ∃ req st, o = (put32 req, st, sh.resp) ∧ W.Sess st b.pk t x req ∧ req.length < 2 ^ 32 ∧
      sh.minReq ≤ req.length ∧ req.length ≤ sh.maxReq := by
  refine .step (.need h.shape) ((Ends.call (.oprf (.blind ..))).bind fun _ e => ?_)
  obtain ⟨req, st, rfl, h1, h2, h3⟩ := e ⟨⟨_, h.mem, rfl⟩, ht, hx⟩
  exact .step (.need rfl) (.step (.check (by simpa using h2)) (.pure ⟨req, st, rfl, h1, h2, h3 _ h.mem rfl _ h.shape⟩))

theorem answers_ok {seen : Bytes → Option Bytes} (hs : ∀ k, seen k = none) (t x) (g : Bytes → Bytes) (l : List (Bytes × St))
    (hl : ∀ p ∈ l, W.Sess p.2 b.pk t x p.1) :
    W.Ok (answers seen t (l.map fun p => (b.sk, p.1, g p.1, sh.resp))) fun o => ∃ rs : List Bytes, o.1 = some rs.flatten ∧
      o.2.length = l.length ∧ List.Forall₂ (fun p r => r.length = sh.resp ∧ W.Resp b.sk t p.1 r) l rs := by
  induction l with
  | nil => exact .pure ⟨[], rfl, rfl, .nil⟩
  | cons p l ih =>
    simp only [List.map_cons, Pw.answers, hs, Option.filter_none]
    refine (Ends.call (.oprf (.evaluate ..))).bind fun _ e => ?_
    obtain ⟨r, rfl, hre, e⟩ := e ⟨_, h.mem, rfl, _, _, hl p (.head _)⟩
    have e : r.length = sh.resp := e _ h.mem rfl _ h.shape
    simp only [e, ne_eq, not_true_eq_false, if_false]
    refine .map ((ih fun q hq => hl q (.tail _ hq)).mono ?_)
    rintro ⟨_, _⟩ ⟨rs, rfl, n, h'⟩
    exact ⟨r :: rs, rfl, congrArg (· + 1) n, .cons ⟨e, hre⟩ h'⟩

theorem finalize_ok {t x} {l : List (Bytes × St)} {rs} (hl : ∀ p ∈ l, W.Sess p.2 b.pk t x p.1)
    (hr : List.Forall₂ (fun p r => r.length = sh.resp ∧ W.Resp b.sk t p.1 r) l rs) :
    W.Ok (finalize (l.map fun p => (p.2, sh.resp)) rs.flatten) (· = (l.map fun _ => W.F b t x, [])) := by
  induction hr with
  | nil => exact .pure rfl
  | cons e _ ih =>
    simp only [List.map_cons, List.flatten_cons, Pw.finalize, ← e.1, List.drop_left]
    refine .step (.check (by simp)) (.step ((Ends.call (.oprf (.finalize ..))).mono fun _ g =>
      g _ h.mem _ _ _ (hl _ (.head _)) (List.take_left ▸ e.2)) (.step (.need rfl) ?_))
    exact .step (by simpa only [e.1] using ih fun q hq => hl q (.tail _ hq)) (.pure rfl)

/-- The key of the envelope. -/
def keyOf (W : Run K St SK) (b : Both K SK) (c : Stretch) (tg x : Bytes) : Bytes :=
  rwF W.f W.hard c b.kref tg x (W.F b tg x)

/-- A first message, the answer, and what the second step then computes. -/
theorem exchange {t : Tables} (ht : t.Room rates) {x : Bytes} (hx : x.length = num(digestBytes)) {r : Record} (hr : r.kref = b.kref)
    (hh : r.handle.length = 32) {n} (hn : n = 1 ∨ n = 2) {tg} (htg : tag "harden" w.tenant r.handle = .ok tg) :
    W.Ok (start W.shape w account x r n) fun o => o.2.account = account ∧ o.2.x = x ∧ o.2.record = r ∧
      W.Ok (answer W.shape rates w.tenant keys t o.1) fun resp => W.Ok (o.2.rw resp) (· = keyOf W b r.stretch tg x) := by
  have tl : tg.length < 1024 := by
    have := tag_length htg
    have e : (str "harden").length = 6 := rfl
    omega
  obtain ⟨y, hy⟩ : ∃ y, put8 r.kref = .ok y := ⟨_, put8_eq_ok.2 ⟨hr ▸ h.short, rfl⟩⟩
  refine .step (.need (hr ▸ h.web)) (.step (.lift htg) (.step (.lift hy) ((Ends.mapM _ fun _ _ =>
    hr ▸ asking_ok h tl hx).bind fun asks ha => .pure ⟨rfl, rfl, rfl, ?_⟩)))
  obtain ⟨l, rfl, ln, hl⟩ : ∃ l : List (Bytes × St), asks = l.map (fun p => (put32 p.1, p.2, sh.resp)) ∧ l.length = n ∧
      ∀ p ∈ l, W.Sess p.2 b.pk tg x p.1 ∧ p.1.length < 2 ^ 32 ∧ sh.minReq ≤ p.1.length ∧ p.1.length ≤ sh.maxReq := by
    have len : asks.length = n := by simpa using ha.length_eq.symm
    refine len ▸ ?_
    clear len hn
    generalize List.replicate n () = u at ha
    induction ha with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons e _ ih =>
      obtain ⟨req, st, rfl, e⟩ := e
      obtain ⟨l, rfl, -, hl⟩ := ih
      exact ⟨(req, st) :: l, rfl, by simp, by simpa using ⟨e, by simpa using hl⟩⟩
  have parse : readMsg.all (r.handle ++ y ++ ((l.map Prod.fst).map put32).flatten) = .ok (r.handle, r.kref, l.map Prod.fst) := by
    rw [Parser.all_eq_ok, readMsg, List.append_assoc, Parser.bind_of_ok (take_append hh _),
      Parser.bind_of_ok (field8_eq_ok.2 ⟨y, hy, rfl⟩),
      Parser.bind_of_ok (requests_eq_ok.2 ⟨by simpa using fun a c e => (hl _ e).2.1, (List.append_nil _).symm,
        by simpa [ln] using hn⟩)]
    rfl
  have sp : ∀ k c, k ≤ 2 → W.Ok (spend rates tg t.now t.full k c t.quota) fun _ => True := fun k c hk => by
    simpa using W.spend (name := tg) (c := c) ht hk true
  have l2 : l.length ≤ 2 := by omega
  simp only [List.map_map, Function.comp_def] at parse ⊢
  refine Ends.bind (Φ := fun o => ∃ rs : List Bytes, o.1 = some rs.flatten ∧
    List.Forall₂ (fun p r => r.length = sh.resp ∧ W.Resp b.sk tg p.1 r) l rs) ?_ ?_
  · refine .step (.lift parse) (.step (.lift htg) ?_)
    simp only [List.map_map, Function.comp_def, hr]
    refine .step (a := l.map fun p => (b.sk, p.1, W.h num(digestBytes) "seen" [b.kref, tg, p.1], sh.resp)) ?_ ?_
    · rw [List.mapM_map]
      exact .mapM_eq _ _ fun p e => .step (.need h.service) (.step (.need h.shape)
        (.step (.check (by simpa using (hl p e).2.2)) (.step (W.hash ..) (.pure rfl))))
    have tail : W.Ok (do
        let (out, fresh) ← Pw.answers t.seen tg (l.map fun p => (b.sk, p.1, W.h num(digestBytes) "seen" [b.kref, tg, p.1], sh.resp))
        let q ← if fresh = [] then pure t.quota else spend rates tg t.now t.full fresh.length true t.quota
        pure (out, fresh, q)) fun o => ∃ rs : List Bytes, o.1 = some rs.flatten ∧
          List.Forall₂ (fun p r => r.length = sh.resp ∧ W.Resp b.sk tg p.1 r) l rs := by
      refine (answers_ok h ht.1 tg x (fun q => W.h num(digestBytes) "seen" [b.kref, tg, q]) l fun p e => (hl p e).1).bind ?_
      rintro o ⟨rs, e, m, f⟩
      dsimp only
      split_ifs
      all_goals first
        | exact .step (.pure rfl) (.pure ⟨rs, e, f⟩)
        | exact (sp _ _ (m ▸ l2)).bind fun _ _ => .pure ⟨rs, e, f⟩
    dsimp only
    split_ifs
    all_goals first
      | exact Ends.bind (Φ := fun _ => True) (by
          simp only [discard, Functor.mapConst, Function.comp_def]
          exact .map (sp _ _ (List.countP_le_length.trans (by simpa using l2)))) fun _ _ => tail
      | exact tail
  · rintro o ⟨rs, e, f⟩
    refine (Ends.need e).mono ?_
    rintro _ rfl
    refine .step (a := W.F b tg x) (.step (finalize_ok h (fun p e => (hl p e).1) f) (.step (.need (a := W.F b tg x) ?_)
      (.step (.check (by simp)) (.pure rfl)))) (hr ▸ Ends.rw W.fixes ..)
    cases l with
    | nil => simp at ln; omega
    | cons => rfl

/-- `rb` holds `secret` for the input `x` under the key. -/
def Stored (W : Run K St SK) (b : Both K SK) (tenant account x secret rb : Bytes) : Prop :=
  ∃ hd n tg, hd.length = 32 ∧ n.length = 32 ∧ tag "harden" tenant hd = .ok tg ∧
    Record.read.all rb = .ok ⟨b.kref, hd, b.stretch, encloseF W.f (keyOf W b b.stretch tg x) [str "harden", account] secret n⟩

theorem tag_ok {hd : Bytes} (hh : hd.length = 32) : ∃ tg, tag "harden" w.tenant hd = .ok tg :=
  ⟨_, tag_eq_ok.2 ⟨_, _, _, put8_eq_ok.2 ⟨by decide, rfl⟩, put8_eq_ok.2 ⟨h.tenant, rfl⟩, put8_eq_ok.2 ⟨by omega, rfl⟩, rfl⟩⟩

theorem stores {t : Tables} (ht : t.Room rates) (hk : w.key.1 = b.kref) (hc : w.stretch = b.stretch) (ok : b.stretch.ok)
    {x hd s : Bytes} {xs} (hxs : W.Ok xs (· = x)) (hx : x.length = num(digestBytes)) (hh : hd.length = 32) (hs : s.length = 32) :
    W.Ok (do
      let n ← enrolment W.shape (w.blank hd).kref
      let (m, p) ← start W.shape w account (← xs) (w.blank hd) n
      pure (m, p, s)) fun o => W.Ok (do pure (← enrolled o.2.1 o.2.2 (← answer W.shape rates w.tenant keys t o.1), o.2.2))
        fun o => o.2 = s ∧ Stored W b w.tenant account x s o.1 := by
  obtain ⟨tg, htg⟩ := tag_ok h hh
  refine Ends.bind (Φ := fun n => n = 1 ∨ n = 2) (.step (.need (hk ▸ h.shape)) (.pure (by split_ifs <;> simp))) fun n hn =>
    .step hxs ((exchange h ht hx (r := w.blank hd) hk hh hn htg).bind ?_)
  rintro ⟨m, p⟩ ⟨e₁, e₂, e₃, g⟩
  refine .pure (g.bind fun resp g => Ends.bind (Φ := Stored W b w.tenant account x s) (.step g
    ((Ends.enclose W.fixes ..).bind ?_)) fun _ e => .pure ⟨rfl, e⟩)
  rintro _ ⟨nn, ln, rfl⟩
  dsimp only at e₁ e₃ ⊢
  rw [e₁, e₃]
  obtain ⟨y, hy⟩ : ∃ y, put8 w.key.1 = .ok y := ⟨_, put8_eq_ok.2 ⟨hk ▸ h.short, rfl⟩⟩
  refine (Ends.lift (by simp only [Record.bytes, Web.blank, hy]; rfl)).mono ?_
  rintro _ rfl
  refine ⟨hd, nn, tg, hh, ln, htg, Record.read_eq_ok.2 ⟨hh, ok, by rw [length_encloseF, ln, hs], ?_⟩⟩
  simp only [Record.bytes, ← hk, ← hc, hy]; rfl

theorem test_ok {t : Tables} (ht : t.Room rates) {pw s rb} (hs : s.length = 32)
    (st : Stored W b w.tenant account (W.h num(digestBytes) "input" [pw]) s rb) :
    W.Ok (test W.shape rates w.tenant account keys w t pw rb) fun o => o.secret = s ∧ o.account = account ∧
      o.handle.length = 32 ∧ o.stale = if b.kref ≠ w.key.1 ∨ b.stretch ≠ w.stretch then some (W.h num(digestBytes) "input" [pw]) else none := by
  obtain ⟨hd, n, tg, hh, ln, htg, rd⟩ := st
  generalize e : encloseF W.f _ _ s n = env at rd
  have v : W.Ok (verify W.shape w account pw (some rb)) fun o => (o.2.1.account = account ∧ o.2.1.x = W.h num(digestBytes) "input" [pw] ∧
      o.2.1.record = ⟨b.kref, hd, b.stretch, env⟩ ∧ W.Ok (answer W.shape rates w.tenant keys t o.1) fun resp =>
        W.Ok (o.2.1.rw resp) (· = keyOf W b b.stretch tg (W.h num(digestBytes) "input" [pw]))) ∧
      o.2.2 = decide (b.kref ≠ w.key.1 ∨ b.stretch ≠ w.stretch) := by
    unfold verify
    refine .step (W.hash ..) (.step (a := ⟨b.kref, hd, b.stretch, env⟩) (.lift rd) (.step (Ends.input W.fixes _) ?_))
    exact (exchange h ht (r := ⟨b.kref, hd, b.stretch, env⟩) (W.len48 ..) rfl hh (.inl rfl) htg).bind fun _ g => .pure ⟨g, rfl⟩
  refine v.bind ?_
  rintro ⟨m, p, _⟩ ⟨⟨e₁, e₂, e₃, g⟩, rfl⟩
  refine g.bind fun resp g => ?_
  dsimp only at e₁ e₂ e₃ g ⊢
  unfold verified
  refine .step g ?_
  rw [e₁, e₂, e₃, ← e]
  exact .step (Ends.disclose W.fixes hs ln) (.pure ⟨rfl, rfl, hh, by simp⟩)

theorem setUp_enrol_ok {t : Tables} (ht : t.Room rates) (hk : w.key.1 = b.kref) (hc : w.stretch = b.stretch) (ok : b.stretch.ok)
    (pw) {keep : Option Bytes} (hs : ∀ s ∈ keep, s.length = 32) :
    W.Ok (setUp W.shape rates w.tenant keys t (enrol W.shape w account pw keep)) fun o => o.2.length = 32 ∧
      (∀ s ∈ keep, o.2 = s) ∧ Stored W b w.tenant account (W.h num(digestBytes) "input" [pw]) o.2 o.1 := by
  unfold setUp enrol
  simp only [bind_assoc]
  refine Ends.bind (Φ := fun s => s.length = 32 ∧ ∀ k ∈ keep, s = k) (by
    cases keep
    exacts [(Ends.rand W.fixes _).mono fun _ e => ⟨e.1, by simp⟩, .pure ⟨hs _ rfl, by simp⟩]) fun s e =>
    (Ends.rand W.fixes _).bind fun hd hh => ?_
  have := stores (account := account) h ht hk hc ok (Ends.input W.fixes pw) (W.len48 ..) hh.1 e.1
  refine Ends.mono (Φ := fun o => o.2 = s ∧ Stored W b w.tenant account (W.h num(digestBytes) "input" [pw]) s o.1) ?_
    fun o g => g.1 ▸ ⟨e.1, e.2, g.2⟩
  simpa only [bind_assoc] using this.bind fun _ g => g

theorem rekey_ok {t : Tables} (ht : t.Room rates) (hk : w.key.1 = b.kref) (hc : w.stretch = b.stretch) (ok : b.stretch.ok)
    {o : Opened} {x} (hx : x.length = num(digestBytes)) (e : o.stale = some x) (hh : o.handle.length = 32) (hs : o.secret.length = 32) :
    W.Ok (setUp W.shape rates w.tenant keys t (rekey W.shape w o)) fun r => Stored W b w.tenant o.account x o.secret r.1 := by
  exact ((stores h ht hk hc ok (.need e) hx hh hs).bind fun _ g => g).mono fun _ g => g.2
end

theorem story_tells {shape rates tenant account t decoy pw pw'} (h₀ : tenant.length < 256) (ht : ∀ i, Tables.Room (t i) rates) :
    Tells (K := K) (St := St) (SK := SK) shape (story shape rates tenant account t decoy pw pw') := by
  rintro W old new rfl hk ne u -
  obtain ⟨⟨s₁, l₁, c₁⟩, s₂, l₂, c₂⟩ : _ ∧ _ := by simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using u
  obtain ⟨sh₁, s₁⟩ := Option.isSome_iff_exists.1 s₁
  obtain ⟨sh₂, s₂⟩ := Option.isSome_iff_exists.1 s₂
  have ne' := beq_false_of_ne ne.symm
  have H₁ : Held W old sh₁ ⟨tenant, (old.kref, old.pk), [], old.stretch, decoy⟩ [(old.kref, old.sk)] :=
    ⟨by simp [hk], s₁, l₁, h₀, by simp, by simp⟩
  have H₂ : Held W old sh₁ ⟨tenant, (new.kref, new.pk), [(old.kref, old.pk)], new.stretch, decoy⟩
      [(new.kref, new.sk), (old.kref, old.sk)] := ⟨by simp [hk], s₁, l₁, h₀, by simp [List.lookup, ne'], by simp [List.lookup, ne']⟩
  have H₃ : Held W new sh₂ ⟨tenant, (new.kref, new.pk), [(old.kref, old.pk)], new.stretch, decoy⟩
      [(new.kref, new.sk), (old.kref, old.sk)] := ⟨by simp [hk], s₂, l₂, h₀, by simp, by simp⟩
  have H₄ : Held W new sh₂ ⟨tenant, (new.kref, new.pk), [], new.stretch, decoy⟩ [(new.kref, new.sk)] :=
    ⟨by simp [hk], s₂, l₂, h₀, by simp, by simp⟩
  refine (setUp_enrol_ok H₁ (ht 0) rfl rfl c₁ pw (keep := none) (by simp)).bind ?_
  rintro ⟨r, k⟩ ⟨lk, -, st⟩
  refine (test_ok H₁ (ht 1) lk st).bind fun o₁ g₁ => (test_ok H₂ (ht 2) lk st).bind fun o₂ g₂ =>
    (rekey_ok H₃ (ht 3) rfl rfl c₂ (W.len48 ..) (g₂.2.2.2.trans (if_pos (.inl ne.symm))) g₂.2.2.1 (g₂.1 ▸ lk)).bind ?_
  rintro ⟨r', _⟩ st'
  rw [g₂.1, g₂.2.1] at st'
  refine (test_ok H₄ (ht 4) lk st').bind fun o₃ g₃ =>
    (setUp_enrol_ok H₄ (ht 5) rfl rfl c₂ pw' (keep := some o₃.secret) (by simpa [g₃.1] using lk)).bind ?_
  rintro ⟨r'', k'⟩ ⟨lk', e, st''⟩
  refine (test_ok H₄ (ht 6) lk' st'').bind fun o₄ g₄ => .pure ?_
  have := (e _ rfl).trans g₃.1
  simp_all

theorem story_correct {Leak} {S : Scheme Bytes H Leak} (hard) {X : S.ClientSim} {cK cL cB cE cF cV : ℕ}
    {shape rates tenant account t decoy pw pw' c₁ c₂} (L : ∀ O, Solid S O shape) (h₀ : tenant.length < 256)
    (ht : ∀ i, Tables.Room (t i) rates) (h₁ : c₁.ok) (h₂ : c₂.ok)
    {ok : Bytes → List Bytes → Prop} (hok : ∀ t x : Bytes, t.length < 1024 → x.length = num(digestBytes) → ok t [x]) {T : ℕ} {ε}
    (hε : ∀ A, (∀ s pk, (A s pk).QBound T) → (rom Bytes H).run (Model.hon (S.honest ok A)) false ≤ ε)
    (hC : S.Costs X cK cL cB cE cF cV) (hT : 2 * (cK + cL) + 530 + 10 * cB + 14 * cE + 12 * cF ≤ T) :
    Pr ((rom Bytes H).run (Model.hon (onFresh S hard c₁ c₂ (story shape rates tenant account t decoy pw pw')))) (¬ ·) ≤
      20 * ε + T ^ 2 / 2 ^ num(digestBits) :=
  fresh_correct hard L (story_tells h₀ ht) (fun _ _ => story_cost ..) h₁ h₂ hok hε hC hT

open Suites Suite Seeding Bridge Consts Nizk
set_option maxRecDepth 8000

set_option maxHeartbeats 1000000 in
protected theorem _root_.Sylvanite.SuiteId.story (s : SuiteId) (ht : s.tagged) {hard shape rates tenant account t decoy pw pw' c₁ c₂}
    (hs : Describes s.C shape (ctBytes s.P + 8 * clFixed s.cl) (ctBytes s.P + 8 * clFixed s.cl + num(digestBytes) * s.cl.l * s.cl.logN))
    (h₀ : tenant.length < 256) (ht' : ∀ i, Tables.Room (t i) rates) (h₁ : c₁.ok) (h₂ : c₂.ok) :
    Pr ((rom Bytes H).run (Model.hon (onFresh
      (Final.scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β)
      hard c₁ c₂ (story shape rates tenant account t decoy pw pw')))) (¬ ·) ≤
      20 * (3 / 2 ^ 72 + (2 ^ 43 + 128 : ℕ) * (2 ^ s.tagBits)⁻¹ + (2 ^ 43 + 2 ^ 42 : ℕ) ^ 2 / 2 ^ num(digestBits - 6)) + (2 ^ 43 : ℕ) ^ 2 / 2 ^ num(digestBits) := by
  have st := fun O => (lazy_agree s.fits s.proofFits s.small s.lazyFits O).typed s.setting.Good
    (lazy_agree s.fits s.proofFits s.small s.lazyFits O).attempts
  refine (congrArg (Pr · _) (rom_congr fun O => (onFresh_twin (st O) (eval_lazyRead O _) (Final.eval_lower _ O) ..).symm)).trans_le ?_
  exact story_correct hard (fun O => .twin (st O) (eval_lazyRead O _) (Final.eval_lower _ O)
      (solid (Setting.uncut_of s.small) s.lens hs (by cases s <;> first | exact absurd ht (by decide) | decide +kernel) (req_of s.small) O))
    h₀ ht' h₁ h₂ (ok := Allowed s.P.nMain s.tagged)
    (fun _ _ a b => by rw [ht, show s.P.nMain = 1 by cases s <;> first | exact absurd ht (by decide) | rfl]; exact ⟨by omega, by simp, rfl, by simp [b]⟩)
    (fun _ hA => (congrArg (fun p : PMF Bool => p false) (rom_congr fun O => honest_twin (st O) (eval_lazyRead O _) (Final.eval_lower _ O) ..)).trans_le
      ((s.correctness hA le_rfl).trans (three _ _ (by cases s <;> decide) (by cases s <;> decide) (by decide))))
    (s.lazy_costs _) (by norm_num)

end Sylvanite.Pw.Harden
