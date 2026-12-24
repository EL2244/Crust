import Refine.MoulinMajorityFull.Proof.JoinOnlineWire
import Refine.MoulinMajorityFull.Proof.JoinPoints
import Refine.MoulinMajorityFull.Proof.LinkKeys
import Refine.MoulinMajorityFull.Proof.PartySoundReady
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority_full
namespace SoundReady
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem online_link {b : link.Base} {H : Here G} (hb : BaseAt b H) (hbare : H.bare = false) (tries msg : Slice U8)
    (l : link.line.Line) :
    (do let b' ← b.signing tries msg; b'.link l) ⦃ x => LinkIs x (onlineHere X.toTables H (bytes tries.val) (bytes msg.val)) .committed ∧
      x.line = l ⦄ := by
  refine spec_bind (link.Base.online_spec b tries msg) fun b' hb' => ?_
  obtain ⟨c1, p1, k1, r1, d1⟩ := hb'
  refine spec_mono (link.Base.link_spec b' l) fun x hx => ?_
  obtain ⟨hl, c2, p2, k2, r2, d2, f2, rk2, s2, m2, -⟩ := hx
  refine ⟨?_, hl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c2, c1]; exact hb.group
  · rw [p2, p1]; exact hb.place
  · intro hnb p j hp hj hk; rw [k2, k1]; exact hb.keys hnb p j hp hj hk
  · intro _; rw [r2, r1]; exact hb.sid
  · intro _
    show bytes x.digest.val = List.ofFn (X.toTables.call (.hash (encode (label "sign" :: [H.l.digest, bytes tries.val, bytes msg.val]))))
    rw [d2, d1, ← hb.digest]
    rfl
  · refine Or.inl ?_
    show x.round.val + H.l.n = H.l.n + 1
    rw [f2]; omega
  · intro h; exact absurd rfl h
  · intro _; exact ⟨rk2, s2⟩
  · intro h; cases h
  · intro h; cases h
  · show x.mode.val = modeOf (onlineHere X.toTables H (bytes tries.val) (bytes msg.val)) .committed
    rw [m2]; simp [modeOf, onlineHere, hbare, link.CLOSED]
  · intro h; cases h

omit X in
theorem meets_run_prefix {T L β γ : Type} {Y : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {R : T → L → β × Here G → Prop} {c : Aeneas.Std.Result (T × L)} {x : Run G γ} {f : γ → Run G β} {H H' : Here G}
    {l : Line} {a : γ} (he : EndsR Y x H l (.ok (a, H')) l) (hm : Meets Y line kind c ((f a).run H') l R) :
    Meets Y line kind c ((x >>= f).run H) l R := by
  unfold Meets at hm ⊢
  intro hg
  have hp := pointsAsked_run_bind (X := Y) x f H l
  rw [he.1] at hp
  have hm := hm fun z hz => hg z (by
    show z ∈ pointsAsked Y (Run.prog (x >>= f) H) l
    rw [hp]; exact List.mem_append_right _ hz)
  have hx := exec_run_bind Y x f H l
  rw [he.1] at hx
  have hx' : exec Y (ExceptT.run (StateT.run (x >>= f) H)) l = exec Y (ExceptT.run (StateT.run (f a) H')) l := hx
  rw [hx']
  exact hm

omit X in
theorem meets_onlineRun {T L : Type} {Y : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {R : T → L → Last Bool × Here G → Prop} {c : Aeneas.Std.Result (T × L)} (K : Kem) (d : Duty G) (keep : OutputShares)
    (pool : ReadyBatch) (data : Bytes) (H : Here G) (l : Line) (rid ts' msg : Bytes) (hdec : decodeParts data = some [rid, ts', msg])
    (hr : rid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val)))
    (hm : Meets Y line kind c ((late K keep (serve d keep) (signingHere H.l.task H.l.party pool (ts'.tail.map (·.val)) msg)).run
        { H with l := onlineLink H.l 0 (List.ofFn (Y.fn (.hash (encode (label "sign" :: [H.l.digest, ts', msg]))))) ts'.tail.length })
        l R) :
    Meets Y line kind c ((onlineRun K d keep pool data).run H) l R := by
  unfold onlineRun
  refine meets_run_prefix (endsR_get (X := Y) H l) ?_
  try dsimp only
  simp only [hdec]
  refine meets_run_prefix (endsR_lift (X := Y) (by
    have := endsP_need (X := Y) (rid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val))) .fail l
    rw [if_pos hr] at this; exact this)) ?_
  try dsimp only
  have hh : EndsP Y (hashAt "sign" [H.l.digest, ts', msg]) l
      (.ok (List.ofFn (Y.fn (.hash (encode (label "sign" :: [H.l.digest, ts', msg])))))) l := by
    unfold hashAt
    exact endsP_map (X := Y) (endsP_query (X := Y) (ends_fn (X := Y) (.hash (encode (label "sign" :: [H.l.digest, ts', msg]))) l))
      List.ofFn
  refine meets_run_prefix (endsR_lift (X := Y) hh) ?_
  try dsimp only
  refine meets_run_prefix (endsR_set (X := Y) H _ l) ?_
  exact hm
end SoundReady
end Refine.MoulinMajorityFull
