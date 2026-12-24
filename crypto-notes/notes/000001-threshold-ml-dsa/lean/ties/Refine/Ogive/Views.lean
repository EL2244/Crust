import Refine.Ogive.Proof.Views
/-! # The views of key generation read all that they bind -/
namespace Refine.Ogive.Main
/-- Names, digests, views and draws of key generation. -/
theorem views : Views := Apart.views
/-- The listed values vary with the hash and fix their parts. -/
theorem binds : Binds := Apart.binds
end Refine.Ogive.Main
